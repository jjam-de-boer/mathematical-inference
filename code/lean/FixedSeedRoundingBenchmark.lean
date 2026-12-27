import Thesis.Probability.Distros.SharedSeedFixedRatePrepare

/-!
Run from `code/lean` with
`lake env lean --run FixedSeedRoundingBenchmark.lean`.

Each size uses the exact cut fields of a path on that many vertices and
threshold two. Computing those fields needs only the vertex and edge
counts. The timed operation is the production cut evaluator, with its
returned fields forced before reading the clock. The codebook is never
constructed. A separate untimed replay measures the largest arithmetic
word. It includes the Horner accumulator at each step and the final cut
fields. A multiplication's partial products and shifts cannot be wider
than its full product, and an addition is at least as wide as both inputs.
A higher-precision call checks overlap using rational cross products.
The proofs of the actual enclosures are `roundCutWords_certified` and
`fastLog_correct`; timing and overlap serve as execution checks.
-/

open Thesis.Probability
open Thesis.Probability.BitStream BitStream.BinaryWord
open Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

private abbrev enc := BinaryNatural.encode
private def dec (word : Bits) : Nat :=
  word.reverse.foldl (fun value digit => digit.toNat+2*value) 0

private theorem dec_eq (word : Bits) : dec word = BinaryNatural.decode word := by
  induction word with
  | nil => rfl
  | cons bit tail ih =>
    simp only [dec,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,BinaryNatural.decode]
    rw [← ih]
    rfl

private def two : Bits := [false,true]

private def wordWidth (f : LogFraction) : Nat := max f.num.length f.den.length

private def hornerProfile (t : LogFraction) (start : Nat) : Nat → LogFraction × Nat
  | 0 => (LogFraction.zero,max (wordWidth t) 1)
  | n+1 =>
    let (tail,peak) := hornerProfile t (start+1) n
    let field := (LogFraction.product t tail).value
    let index := enc (start+1)
    let top := (multiplyStack index field.num).value
    let sum := (addStack false top field.den).value
    let bot := (multiplyStack index field.den).value
    let head : LogFraction := ⟨sum,bot⟩
    (head,max peak (max index.length (max (wordWidth field) (wordWidth head))))

private def prefixProfile (t : LogFraction) (terms : Nat) : LogFraction × Nat :=
  let (body,peak) := hornerProfile t 0 terms
  let value := (LogFraction.product t body).value
  (value,max peak (wordWidth value))

private def magnitudeWidths (a b : Bits) (p : Nat) : Nat × LogFraction × Nat :=
  let normalized := (logRange a b).value
  let k := normalized.exponent
  let reduced : LogFraction := ⟨(subtract a normalized.denominator).value,a⟩
  let half : LogFraction := ⟨[true],two⟩
  let m := logTerms p k
  let (y,wy) := prefixProfile reduced m
  let (z,wz) := prefixProfile half m
  let index := enc k
  let scaled := (LogFraction.product ⟨index,[true]⟩ z).value
  let result := (LogFraction.sum y scaled).value
  (m,result,max (max a.length (normalized.denominator.length+1))
    (max wy (max wz (max index.length (max (wordWidth scaled) (wordWidth result))))))

private def agrees (a b : Int) (ad bd p extra factor : Nat) : Bool :=
  let diff := (a*(bd : Int)-b*(ad : Int)).natAbs
  decide (diff * 2^(p+extra) ≤ factor*(2^extra+1)*ad*bd)

private def benchCut (n : Nat) : IO Unit := do
  let anchor := blockSize n (n-1)
  let fields := (cutFields (enc n) (enc anchor) (enc 2)).value
  let p := (activeWidth fields.stepScale).value
  let weight : LogFraction := ⟨fields.coefficientNum,fields.coefficientDen⟩
  let start ← IO.monoNanosNow
  let result := (storedCut fields).value
  let cutWidth := max result.pos.length (max result.neg.length result.den.length)
  let cutNum := (dec result.pos : Int) - (dec result.neg : Int)
  let cutDen := dec result.den
  let stop ← IO.monoNanosNow
  let check := (roundCutWords fields.argumentNum weight (p+6)).value
  let checkNum := (dec check.pos : Int) - (dec check.neg : Int)
  let checkDen := dec check.den
  unless cutDen > 0 && checkDen > 0 && agrees cutNum checkNum cutDen checkDen p 6 3 do
    throw (IO.userError ("cut interval overlap failed for n=" ++ toString n))
  let zeroReply := Distros.SharedSeedAcceptance.FrontierPrecision.WordQuery.replyCodec.encode ([],[],[true])
  unless (finishFixed result zeroReply).value == some [decide (cutNum ≤ 0)] do
    throw (IO.userError ("wide reply comparison failed for n=" ++ toString n))
  let (large,approx,wl) := magnitudeWidths fields.argumentNum two p
  let (small,_,ws) := magnitudeWidths (enc 3) two p
  let scale := (LogFraction.product weight approx).value
  let peak := max (max wl ws) (max (wordWidth weight) (max (wordWidth scale) cutWidth))
  IO.println s!"n={n}  bits={p}  terms={large}/{small}  peak={peak}  time_us={(stop-start)/1000}  overlap=ok"

private def benchLog (a b p : Nat) : IO Unit := do
  let aw := enc a
  let bw := enc b
  let start ← IO.monoNanosNow
  let value := (fastLog aw bw p).value
  let top := (dec value.magnitude.num : Int) * (if value.negative then -1 else 1)
  let bottom := dec value.magnitude.den
  let stop ← IO.monoNanosNow
  let check := (fastLog aw bw (p+6)).value
  let high := (dec check.magnitude.num : Int) * (if check.negative then -1 else 1)
  let den := dec check.magnitude.den
  unless bottom > 0 && den > 0 && agrees top high bottom den p 6 1 && (a != b || top == 0) do
    throw (IO.userError "log interval overlap or log(1) check failed")
  let (terms,profile,peak) := if a < b then magnitudeWidths bw aw p else magnitudeWidths aw bw p
  unless profile.num == value.magnitude.num && profile.den == value.magnitude.den do
    throw (IO.userError "log profile disagreed with the measured execution")
  IO.println s!"log {a}/{b}  bits={p}  terms={terms}/each  peak={peak}  time_us={(stop-start)/1000}  overlap=ok"

def main : IO Unit := do
  let output ← IO.getStdout
  for n in [2,8,32,128] do
    benchCut n
    output.flush
  for (a,b) in [(1,1),(255,128),(2,1),(257,128),(128,257),(16,1)] do
    benchLog a b 32
    output.flush
