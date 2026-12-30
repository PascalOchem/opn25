import Std

/-!
# A 23-state binary Turing machine for odd perfect numbers

Run `lean OPN23.lean` with Lean 4.19.0 and its standard library.
The state set is A through W. The only undefined instruction is P on 0.
The main theorem `OPN23.halts_zero_tape_iff` uses an all-zero tape
indexed by the integers. The head starts at 0 in A. The theorem
`OPN23.table_code` checks the machine's bbchallenge string.

The first candidate is 3 after 58 transitions. At the start of trial
m = 2, ..., n the machine is in B on the first cell of
  1^(n-m) 0 0 1^(m-1) 0 1^(s+1) 0 1^r.
The spent budget s+1 is the sum of the positive divisors below m.
The remaining budget is r = n-(s+1). The first unit pays for 1.

A trial tests m | n by cycling a hole through m cells. On success
the machine tries to subtract m, one unit at a time. It also tries n,
so every candidate eventually exhausts its budget. At a failed debit,
h units of the current divisor have been paid and a = n-m.

* If h > 0 then O reads 1 and the candidate is rejected.
* If h = 0 then O reads 0 and P inspects the preceding cell.
  P reads 0 exactly when a = 0, in which case the machine halts.
* If h = 0 and a > 0, a strict prefix has used up the budget.
  The two leading cells of the restored divisor exist because m ≥ 2.
  J, V, K, R and Q use them to rejoin the ordinary restart routine.

The same path via P, J and V is used during startup. There the second
cell is 0 when K inspects it after 23 transitions. This supplies a
different branch without any state reserved for initialization.

Rejection always leads to the first trial for n+2. No assumption on
the occurrence of exact sums of strict divisor prefixes is needed.
-/

namespace OPN23

inductive State where
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R | S | T | U | V | W
  deriving DecidableEq, Repr

inductive Dir where
  | L | R
  deriving DecidableEq, Repr

structure Action where
  write : Bool
  move : Dir
  next : State
  deriving DecidableEq, Repr

/-- One row per state, in order from A to W. Each instruction gives the
written symbol, the head movement and the new state. P reading 0 halts. -/
def instruction : State → Bool → Option Action
  | .A, false => some ⟨true, .L, .S⟩
  | .A, true => some ⟨true, .R, .A⟩
  | .B, false => some ⟨false, .L, .S⟩
  | .B, true => some ⟨false, .R, .C⟩
  | .C, false => some ⟨false, .R, .D⟩
  | .C, true => some ⟨true, .R, .C⟩
  | .D, false => some ⟨true, .R, .E⟩
  | .D, true => some ⟨true, .R, .D⟩
  | .E, false => some ⟨true, .R, .K⟩
  | .E, true => some ⟨false, .L, .F⟩
  | .F, false => some ⟨false, .L, .H⟩
  | .F, true => some ⟨true, .L, .F⟩
  | .G, false => some ⟨false, .R, .E⟩
  | .G, true => some ⟨true, .L, .G⟩
  | .H, false => some ⟨true, .R, .B⟩
  | .H, true => some ⟨true, .L, .H⟩
  | .I, false => some ⟨false, .R, .C⟩
  | .I, true => some ⟨true, .R, .A⟩
  | .J, false => some ⟨false, .R, .V⟩
  | .J, true => some ⟨false, .L, .T⟩
  | .K, false => some ⟨true, .R, .W⟩
  | .K, true => some ⟨true, .L, .R⟩
  | .L, false => some ⟨false, .R, .I⟩
  | .L, true => some ⟨true, .R, .L⟩
  | .M, false => some ⟨false, .L, .N⟩
  | .M, true => some ⟨true, .L, .M⟩
  | .N, false => some ⟨true, .L, .O⟩
  | .N, true => some ⟨true, .L, .N⟩
  | .O, false => some ⟨false, .L, .P⟩
  | .O, true => some ⟨true, .L, .Q⟩
  | .P, false => none
  | .P, true => some ⟨true, .R, .J⟩
  | .Q, false => some ⟨false, .R, .W⟩
  | .Q, true => some ⟨true, .L, .Q⟩
  | .R, false => some ⟨true, .R, .Q⟩
  | .R, true => some ⟨false, .L, .G⟩
  | .S, false => some ⟨false, .L, .J⟩
  | .S, true => some ⟨true, .L, .S⟩
  | .T, false => some ⟨false, .R, .B⟩
  | .T, true => some ⟨true, .L, .T⟩
  | .U, false => some ⟨true, .L, .M⟩
  | .U, true => some ⟨false, .L, .V⟩
  | .V, false => some ⟨false, .R, .L⟩
  | .V, true => some ⟨false, .R, .K⟩
  | .W, false => some ⟨true, .R, .U⟩
  | .W, true => some ⟨false, .L, .R⟩

/-- Serialization in bbchallenge notation. The alphabetically ordered list
specifies the row order and the letters used for successor states. -/
def states : List State :=
  [.A,.B,.C,.D,.E,.F,.G,.H,.I,.J,.K,.L,.M,.N,.O,.P,.Q,.R,.S,.T,.U,.V,.W]

theorem state_count : states.length = 23 ∧ states.Nodup := by decide

theorem all_states (q : State) : q ∈ states := by
  cases q <;> decide

theorem sole_halt (q : State) (b : Bool) :
    instruction q b = none ↔ q = .P ∧ b = false := by
  cases q <;> cases b <;> decide

private def encodeAction : Option Action → String
  | none => "---"
  | some a => String.mk [if a.write then '1' else '0',
                  if a.move == .R then 'R' else 'L',
                  Char.ofNat ('A'.toNat + states.idxOf a.next)]

def machineCode : String := String.intercalate "_" (states.map fun q =>
  encodeAction (instruction q false) ++ encodeAction (instruction q true))

set_option maxRecDepth 4096 in
theorem table_code : machineCode =
  "1LS1RA_0LS0RC_0RD1RC_1RE1RD_1RK0LF_0LH1LF_0RE1LG_1RB1LH_0RC1RA_0RV0LT_1RW1LR_0RI1RL_0LN1LM_1LO1LN_0LP1LQ_---1RJ_0RW1LQ_1RQ0LG_0LJ1LS_0RB1LT_1LM0LV_0RL0RK_1RU0LR" := by decide

/-- Two stacks describe the cells to the left and right of the head.
The low bit is the nearest cell. High bits are zero, so this encodes a tape
with finite support on the integer line, up to translation of the head. -/
structure Config where
  state : State
  left : Nat
  head : Bool
  right : Nat
  deriving DecidableEq, Repr

def push (b : Bool) (t : Nat) : Nat := 2*t + b.toNat
def top (t : Nat) : Bool := decide (t % 2 = 1)
def pop (t : Nat) : Nat := t / 2

@[simp] theorem top_push (b : Bool) (t : Nat) : top (push b t) = b := by
  cases b <;> simp [top, push, Nat.mul_comm, Nat.add_mod]
@[simp] theorem pop_push (b : Bool) (t : Nat) : pop (push b t) = t := by
  cases b <;> simp [pop, push] <;> omega

def step (c : Config) : Option Config := do
  let a ← instruction c.state c.head
  match a.move with
  | .R => return ⟨a.next, push a.write c.left, top c.right, pop c.right⟩
  | .L => return ⟨a.next, pop c.left, top c.left, push a.write c.right⟩

def blank : Config := ⟨.A, 0, false, 0⟩

/-- `none` means the machine has halted. It is absorbing. -/
def run : Nat → Option Config → Option Config
  | 0, c => c
  | n+1, c => run n (c.bind step)

def Halts (c : Config) : Prop := ∃ n, run n (some c) = none
def Reach (c e : Config) : Prop := ∃ n, run n (some c) = some e
def Later (c e : Config) : Prop := ∃ n, 0 < n ∧ run n (some c) = some e

private theorem run_add (n k : Nat) (c : Option Config) :
    run (n+k) c = run k (run n c) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih => simpa only [Nat.succ_add, run] using ih (c.bind step)

@[simp] private theorem run_none (n : Nat) : run n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem reflR (c : Config) : Reach c c := ⟨0, rfl⟩
private theorem transR {c d e : Config} (h : Reach c d) (g : Reach d e) : Reach c e := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk⟩ := g
  exact ⟨n+k, by rw [run_add, hn, hk]⟩

private theorem prefixLater {c d e : Config} (h : Reach c d) (g : Later d e) : Later c e := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, pos, hk⟩ := g
  exact ⟨n+k, by omega, by rw [run_add, hn, hk]⟩

private theorem prefixHalts {c d : Config} (h : Reach c d) (g : Halts d) : Halts c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk⟩ := g
  exact ⟨n+k, by rw [run_add, hn, hk]⟩

private theorem later_of_ne {c d : Config} (h : Reach c d) (hne : c ≠ d) : Later c d := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact False.elim (hne (Option.some.inj hn))
  | succ n => exact ⟨n+1, by omega, hn⟩

/-- Scan a stack from the indicated direction. The first stack is behind
the head. The second includes the scanned cell and the cells ahead. -/
private def face (q : State) : Dir → Nat → Nat → Config
  | .R, u, v => ⟨q, u, top v, pop v⟩
  | .L, u, v => ⟨q, pop v, top v, u⟩

private def flip : Dir → Dir | .L => .R | .R => .L

private theorem straight (q p : State) (d : Dir) (b w : Bool) (u v : Nat)
    (h : instruction q b = some ⟨w,d,p⟩) :
    Reach (face q d u (push b v)) (face p d (push w u) v) := by
  refine ⟨1, ?_⟩
  cases d <;> simp [run, step, face, h]
private theorem turn (q p : State) (d : Dir) (b w : Bool) (u v : Nat)
    (h : instruction q b = some ⟨w,flip d,p⟩) :
    Reach (face q d u (push b v)) (face p (flip d) (push w v) u) := by
  refine ⟨1, ?_⟩
  cases d <;> simp_all [run, step, face, flip]

private theorem stop (u v : Nat) : Halts (face .P .L u (push false v)) := by
  exact ⟨1, by simp [run, step, face, instruction]⟩

private def ones : Nat → Nat → Nat
  | 0, t => t
  | k+1, t => push true (ones k t)

private theorem ones_join (n m t : Nat) : ones n (ones m t) = ones (n+m) t := by
  induction n with
  | zero => simp [ones]
  | succ n ih => simp [ones, Nat.succ_add, ih]

private theorem sweep (q : State) (d : Dir) (k u v : Nat)
    (h : instruction q true = some ⟨true,d,q⟩) :
    Reach (face q d u (ones k v)) (face q d (ones k u) v) := by
  induction k generalizing u with
  | zero => exact reflR _
  | succ k ih =>
    apply transR (straight q q d true true u (ones k v) h)
    have eqn : ones k (push true u) = ones (k+1) u := by
      exact ones_join k 1 u
    simpa only [eqn] using ih (push true u)

private abbrev z := push false

/-- At B, i cells have been processed and k remain. There are h ones
before the divisor hole and t after it. The budget has s+1 spent units
and r remaining units. The initial unit accounts for divisor 1. -/
private def Q (s r i k h t : Nat) : Config :=
  face .B .R (ones i 0)
    (ones k (z (ones h (z (ones t (z (ones (s+1) (z (ones r 0)))))))))

/-- A debit starts in C immediately to the right of the erased cell.
The a = n-m cells on the left are untouched. -/
private def K (s r a h t : Nat) : Config :=
  face .C .R (z (ones h (z (ones a 0))))
    (ones t (z (ones (s+1) (z (ones r 0)))))

/-- Transfer the last of a cells into the field of size m. -/
private def A (s r a m : Nat) : Config :=
  face .J .L (z (ones m (z (ones (s+1) (z (ones r 0)))))) (ones a 0)

def start (n : Nat) := Q 0 (n-1) 0 (n-2) 0 1

-- On the blank run P, J and V lead to K on 0. In the strict-prefix
-- case proved in emptyH below, the same path leads to K on 1.
set_option maxRecDepth 8192 in
theorem startup_branch :
    run 23 (some blank) = some ⟨.K, 4, false, 31⟩ := by decide

set_option maxRecDepth 8192 in
theorem startup_steps : run 58 (some blank) = some (start 3) := by decide
theorem startup : Reach blank (start 3) := ⟨58, startup_steps⟩

-- Each proof below is a sequence of actual transitions. An instruction
-- marked "sweep" abbreviates k applications of one table entry.
private theorem asRun (u : Nat) : push true u = ones 1 u := rfl
private theorem shiftOne (n t : Nat) : ones n (push true t) = push true (ones n t) :=
  ones_join n 1 t
private theorem emptyRun (u : Nat) : ones 0 u = u := rfl
private theorem blankZero : z 0 = 0 := rfl

local macro "finishTape" : tactic => `(tactic|
  first | exact reflR _
        | apply reflR
        | (simp only [Q, K, A, asRun, ones_join, emptyRun, blankZero,
                Nat.add_zero, Nat.zero_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
           ; exact reflR _))

-- B advances once through the n-m cells while the divisor-field hole cycles.
private theorem passNext (s r i k h t : Nat) :
    Reach (Q s r i (k+1) h (t+1)) (Q s r (i+1) k (h+1) t) := by
  unfold Q
  apply transR (straight .B .C .R true false _ _ rfl)
  apply transR (sweep .C .R k _ _ rfl)
  apply transR (straight .C .D .R false false _ _ rfl)
  apply transR (sweep .D .R h _ _ rfl)
  apply transR (straight .D .E .R false true _ _ rfl)
  apply transR (turn .E .F .R true false _ _ rfl)
  apply transR (straight .F .F .L true true _ _ rfl)
  apply transR (sweep .F .L h _ _ rfl)
  apply transR (straight .F .H .L false false _ _ rfl)
  apply transR (sweep .H .L k _ _ rfl)
  apply transR (turn .H .B .L false true _ _ rfl)
  finishTape

private theorem passWrap (s r i k h : Nat) :
    Reach (Q s r i (k+1) h 0) (Q s r (i+1) k 0 h) := by
  unfold Q
  apply transR (straight .B .C .R true false _ _ rfl)
  apply transR (sweep .C .R k _ _ rfl)
  apply transR (straight .C .D .R false false _ _ rfl)
  apply transR (sweep .D .R h _ _ rfl)
  apply transR (straight .D .E .R false true _ _ rfl)
  apply transR (straight .E .K .R false true _ _ rfl)
  apply transR (turn .K .R .R true true _ _ rfl)
  apply transR (straight .R .G .L true false _ _ rfl)
  apply transR (straight .G .G .L true true _ _ rfl)
  apply transR (sweep .G .L h _ _ rfl)
  apply transR (turn .G .E .L false false _ _ rfl)
  simp only [ones, shiftOne]
  apply transR (turn .E .F .R true false _ _ rfl)
  apply transR (straight .F .H .L false false _ _ rfl)
  apply transR (sweep .H .L k _ _ rfl)
  apply transR (turn .H .B .L false true _ _ rfl)
  finishTape

private theorem foundDivisor (s r a t : Nat) :
    Reach (Q s r a 0 0 t) (K s r a 0 t) := by
  unfold Q K
  apply transR (turn .B .S .R false false _ _ rfl)
  apply transR (sweep .S .L a _ _ rfl)
  apply transR (straight .S .J .L false false _ 0 rfl)
  apply transR (turn .J .V .L false false _ 0 rfl)
  apply transR (straight .V .L .R false false _ _ rfl)
  apply transR (sweep .L .R a _ _ rfl)
  apply transR (straight .L .I .R false false _ _ rfl)
  apply transR (straight .I .C .R false false _ _ rfl)
  finishTape

private theorem missedDivisor (s r a h t : Nat) :
    Reach (Q s r a 0 (h+1) t) (A s r a (h+t+2)) := by
  unfold Q A
  apply transR (turn .B .S .R false false _ _ rfl)
  apply transR (sweep .S .L a _ _ rfl)
  apply transR (straight .S .J .L false false _ 0 rfl)
  apply transR (turn .J .V .L false false _ 0 rfl)
  apply transR (straight .V .L .R false false _ _ rfl)
  apply transR (sweep .L .R a _ _ rfl)
  apply transR (straight .L .I .R false false _ _ rfl)
  apply transR (straight .I .A .R true true _ _ rfl)
  apply transR (sweep .A .R h _ _ rfl)
  apply transR (turn .A .S .R false true _ _ rfl)
  apply transR (sweep .S .L h _ _ rfl)
  apply transR (straight .S .S .L true true _ _ rfl)
  apply transR (straight .S .J .L false false _ _ rfl)
  finishTape

-- From each configuration K the machine charges one unit of the budget.
private theorem debitNext (s r a h t : Nat) :
    Reach (K s (r+1) a h (t+1)) (K (s+1) r a (h+1) t) := by
  unfold K
  apply transR (straight .C .C .R true true _ _ rfl)
  apply transR (sweep .C .R t _ _ rfl)
  apply transR (straight .C .D .R false false _ _ rfl)
  apply transR (straight .D .D .R true true _ _ rfl)
  apply transR (sweep .D .R s _ _ rfl)
  apply transR (straight .D .E .R false true _ _ rfl)
  apply transR (turn .E .F .R true false _ _ rfl)
  apply transR (straight .F .F .L true true _ _ rfl)
  apply transR (sweep .F .L s _ _ rfl)
  apply transR (straight .F .F .L true true _ _ rfl)
  apply transR (straight .F .H .L false false _ _ rfl)
  apply transR (sweep .H .L t _ _ rfl)
  apply transR (straight .H .H .L true true _ _ rfl)
  apply transR (turn .H .B .L false true _ _ rfl)
  apply transR (straight .B .C .R true false _ _ rfl)
  finishTape

private theorem debitDone (s r a h : Nat) :
    Reach (K s (r+1) a h 0) (A (s+1) r a (h+1)) := by
  unfold K A
  apply transR (straight .C .D .R false false _ _ rfl)
  apply transR (straight .D .D .R true true _ _ rfl)
  apply transR (sweep .D .R s _ _ rfl)
  apply transR (straight .D .E .R false true _ _ rfl)
  apply transR (turn .E .F .R true false _ _ rfl)
  apply transR (straight .F .F .L true true _ _ rfl)
  apply transR (sweep .F .L s _ _ rfl)
  apply transR (straight .F .F .L true true _ _ rfl)
  apply transR (straight .F .H .L false false _ _ rfl)
  apply transR (turn .H .B .L false true _ _ rfl)
  apply transR (turn .B .S .R false false _ _ rfl)
  apply transR (straight .S .S .L true true _ _ rfl)
  apply transR (sweep .S .L h _ _ rfl)
  apply transR (straight .S .J .L false false _ _ rfl)
  finishTape

private theorem advance (s r a m : Nat) :
    Reach (A s r (a+1) m) (Q s r 0 a 0 m) := by
  unfold A Q
  apply transR (straight .J .T .L true false _ _ rfl)
  apply transR (sweep .T .L a _ _ rfl)
  apply transR (turn .T .B .L false false _ 0 rfl)
  finishTape

-- W advances a hole through the remaining part of the old candidate.
private def carry (a k s : Nat) : Config :=
  face .W .R (z (ones a 0)) (ones k (z (ones (s+5) 0)))

private theorem carry_next (a k s : Nat) :
    Reach (carry a (k+1) s) (carry (a+1) k s) := by
  unfold carry
  apply transR (turn .W .R .R true false _ _ rfl)
  apply transR (turn .R .Q .L false true _ _ rfl)
  apply transR (straight .Q .W .R false false _ _ rfl)
  finishTape

private theorem carry_done (a s : Nat) :
    Reach (carry a 0 s) (A 0 (s+1) (a+1) 1) := by
  unfold carry A
  apply transR (straight .W .U .R false true _ _ rfl)
  apply transR (turn .U .V .R true false _ _ rfl)
  apply transR (turn .V .K .L true false _ _ rfl)
  apply transR (straight .K .W .R false true _ _ rfl)
  apply transR (turn .W .R .R true false _ _ rfl)
  apply transR (straight .R .G .L true false _ _ rfl)
  apply transR (turn .G .E .L false false _ _ rfl)
  apply transR (straight .E .K .R false true _ _ rfl)
  apply transR (straight .K .W .R false true _ _ rfl)
  apply transR (turn .W .R .R true false _ _ rfl)
  apply transR (straight .R .G .L true false _ _ rfl)
  apply transR (straight .G .G .L true true _ _ rfl)
  apply transR (turn .G .E .L false false _ _ rfl)
  apply transR (turn .E .F .R true false _ _ rfl)
  apply transR (straight .F .H .L false false _ _ rfl)
  apply transR (turn .H .B .L false true _ _ rfl)
  apply transR (turn .B .S .R false false _ _ rfl)
  apply transR (straight .S .S .L true true _ _ rfl)
  apply transR (sweep .S .L a _ _ rfl)
  apply transR (straight .S .J .L false false _ 0 rfl)
  apply transR (turn .J .V .L false false _ 0 rfl)
  apply transR (straight .V .L .R false false _ _ rfl)
  apply transR (sweep .L .R a _ _ rfl)
  apply transR (straight .L .L .R true true _ _ rfl)
  apply transR (straight .L .I .R false false _ _ rfl)
  apply transR (straight .I .C .R false false _ _ rfl)
  apply transR (straight .C .D .R false false _ _ rfl)
  apply transR (straight .D .E .R false true _ _ rfl)
  apply transR (turn .E .F .R true false _ _ rfl)
  apply transR (straight .F .F .L true true _ _ rfl)
  apply transR (straight .F .H .L false false _ _ rfl)
  apply transR (turn .H .B .L false true _ _ rfl)
  apply transR (turn .B .S .R false false _ _ rfl)
  apply transR (straight .S .S .L true true _ _ rfl)
  apply transR (straight .S .J .L false false _ _ rfl)
  finishTape

private theorem carry_all (a k s : Nat) :
    Reach (carry a k s) (A 0 (s+1) (a+k+1) 1) := by
  induction k generalizing a with
  | zero => exact carry_done a s
  | succ k ih =>
    have h := transR (carry_next a k s) (ih (a+1))
    simpa only [show a+1+k = a+(k+1) by omega] using h

-- E, K, W and U append four ones in total.
-- The old divisor hole is filled and O checks the cell to its left.
private def checkLeft (s a h t : Nat) : Config :=
  face .O .L (ones (t+1) (z (ones (s+5) 0))) (ones h (z (ones a 0)))

private theorem exhausted (s a h t : Nat) :
    Reach (K s 0 a h t) (checkLeft (s+1) a h t) := by
  unfold K checkLeft
  apply transR (sweep .C .R t _ _ rfl)
  apply transR (straight .C .D .R false false _ _ rfl)
  apply transR (straight .D .D .R true true _ _ rfl)
  apply transR (sweep .D .R s _ _ rfl)
  apply transR (straight .D .E .R false true _ _ rfl)
  apply transR (straight .E .K .R false true _ 0 rfl)
  apply transR (straight .K .W .R false true _ 0 rfl)
  apply transR (straight .W .U .R false true _ 0 rfl)
  apply transR (turn .U .M .R false true _ 0 rfl)
  apply transR (straight .M .M .L true true _ _ rfl)
  apply transR (straight .M .M .L true true _ _ rfl)
  apply transR (straight .M .M .L true true _ _ rfl)
  apply transR (straight .M .M .L true true _ _ rfl)
  apply transR (sweep .M .L s _ _ rfl)
  apply transR (straight .M .M .L true true _ _ rfl)
  apply transR (straight .M .N .L false false _ _ rfl)
  apply transR (sweep .N .L t _ _ rfl)
  apply transR (straight .N .O .L false true _ _ rfl)
  finishTape

private theorem nonemptyH (s a h t : Nat) :
    Reach (checkLeft s a (h+1) t) (carry a (h+t+2) s) := by
  unfold checkLeft carry
  apply transR (straight .O .Q .L true true _ _ rfl)
  apply transR (sweep .Q .L h _ _ rfl)
  apply transR (turn .Q .W .L false false _ _ rfl)
  finishTape

-- Failure on the very first unit of a proper divisor m = t+2.
-- V erases its first 1. K reads the next 1, so R restores the first.
private theorem emptyH (s a t : Nat) :
    Reach (checkLeft s (a+1) 0 (t+1)) (carry (a+1) (t+2) s) := by
  unfold checkLeft carry
  apply transR (straight .O .P .L false false _ _ rfl)
  apply transR (turn .P .J .L true true _ _ rfl)
  apply transR (straight .J .V .R false false _ _ rfl)
  apply transR (straight .V .K .R true false _ _ rfl)
  apply transR (turn .K .R .R true true _ _ rfl)
  apply transR (turn .R .Q .L false true _ _ rfl)
  apply transR (turn .Q .Q .R true true _ _ rfl)
  apply transR (straight .Q .Q .L true true _ _ rfl)
  apply transR (turn .Q .W .L false false _ _ rfl)
  finishTape

private theorem acceptFinal (s t : Nat) :
    Halts (K s 0 0 0 t) := by
  apply prefixHalts (exhausted s 0 0 t)
  unfold checkLeft
  apply prefixHalts (straight .O .P .L false false _ _ rfl)
  exact stop _ 0

/-! ## From tape macros to trial division -/

private theorem pass_all (s r i k m : Nat) (hm : 0 < m) :
    Reach (Q s r i k (i%m) (m-1-i%m))
          (Q s r (i+k) 0 ((i+k)%m) (m-1-(i+k)%m)) := by
  induction k generalizing i with
  | zero => exact reflR _
  | succ k ih =>
    have hlt := Nat.mod_lt i hm
    have inc : Reach (Q s r i (k+1) (i%m) (m-1-i%m))
                     (Q s r (i+1) k ((i+1)%m) (m-1-(i+1)%m)) := by
      by_cases h : i%m + 1 < m
      · have e : (i+1)%m = i%m+1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
        rw [e]
        have gap : m-1-i%m = (m-1-(i%m+1))+1 := by omega
        simpa only [←gap] using passNext s r i k (i%m) (m-1-(i%m+1))
      · have full : i%m + 1 = m := by omega
        have e : (i+1)%m = 0 := by rw [← Nat.mod_add_mod, full, Nat.mod_self]
        rw [e, show m-1-i%m = 0 by omega, show m-1-0 = i%m by omega]
        exact passWrap s r i k (i%m)
    have next := transR inc (ih (i+1))
    simpa only [show i+1+k = i+(k+1) by omega] using next

private theorem trial_divides (s r a m : Nat) (hm : 0 < m) (hd : m ∣ a+m) :
    Reach (Q s r 0 a 0 (m-1)) (K s r a 0 (m-1)) := by
  have ep : a%m = 0 := by simpa using Nat.mod_eq_zero_of_dvd hd
  have path := pass_all s r 0 a m hm
  simp only [Nat.zero_add, Nat.zero_mod, Nat.sub_zero, ep] at path
  exact transR path (foundDivisor s r a (m-1))

private theorem trial_misses (s r a m : Nat) (hm : 0 < m) (hd : ¬ m ∣ a+m) :
    Reach (Q s r 0 a 0 (m-1)) (A s r a m) := by
  have path := pass_all s r 0 a m hm
  simp only [Nat.zero_add, Nat.zero_mod, Nat.sub_zero] at path
  have hz : a%m ≠ 0 := by
    intro he
    exact hd (Nat.dvd_iff_mod_eq_zero.mpr (by simpa using he))
  have hlt := Nat.mod_lt a hm
  let h := a%m-1
  have ep : a%m = h+1 := by dsimp [h]; omega
  let t := m-1-a%m
  have total : h+t+2 = m := by dsimp [h,t]; omega
  have dispatch := missedDivisor s r a h t
  rw [←ep, total] at dispatch
  exact transR path dispatch

private theorem pay (s u a h t : Nat) :
    Reach (K s (u+(t+1)) a h t) (A (s+(t+1)) u a (h+t+1)) := by
  induction t generalizing s h with
  | zero => simpa using debitDone s u a h
  | succ t ih =>
    have path := transR (debitNext s (u+(t+1)) a h t) (ih (s+1) (h+1))
    simpa only [show u+(t+1)+1 = u+(t+1+1) by omega,
                show s+1+(t+1) = s+(t+1+1) by omega,
                show h+1+t+1 = h+(t+1)+1 by omega] using path

private theorem drain (s r a h t : Nat) :
    Reach (K s r a h (t+r)) (K (s+r) 0 a (h+r) t) := by
  induction r generalizing s h with
  | zero => exact reflR _
  | succ r ih =>
    have path := transR (debitNext s r a h (t+r)) (ih (s+1) (h+1))
    simpa only [show s+1+r = s+(r+1) by omega, show h+1+r = h+(r+1) by omega] using path

/-- Sum of the positive divisors of n strictly less than k. -/
def sumBelow (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumBelow n k + if 0 < k ∧ k ∣ n then k else 0

private theorem sum_mono (n : Nat) {k l : Nat} (h : k ≤ l) :
    sumBelow n k ≤ sumBelow n l := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction v with
  | zero => exact Nat.le_refl _
  | succ v ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem sum_two (n : Nat) : sumBelow n 2 = 1 := by simp [sumBelow, Nat.one_dvd]

def Result (n : Nat) (c : Config) : Prop :=
  (sumBelow n n = n ∧ Halts c) ∨
  (sumBelow n n ≠ n ∧ Later c (start (n+2)))

private theorem beforeResult {n : Nat} {c d : Config} (h : Reach c d)
    (g : Result n d) : Result n c := by
  rcases g with ⟨eq, stop⟩ | ⟨ne, cont⟩
  · exact Or.inl ⟨eq, prefixHalts h stop⟩
  · exact Or.inr ⟨ne, prefixLater h cont⟩

-- If h = 0 on a rejected trial then a is positive and m = t+1 ≥ 2.
private theorem restart (b a h t : Nat)
    (hn : a+h+t+1 = b+1) (good : 0<h ∨ (0<a ∧ 0<t)) :
    Later (K b 0 a h t) (start (b+1+2)) := by
  apply later_of_ne
  · have ready : Reach (A 0 (b+1+1) (b+1+1) 1) (start (b+1+2)) := by
      simpa [start] using advance 0 (b+1+1) (b+1) 1
    refine transR (exhausted b a h t) (transR ?_ ready)
    cases h with
    | zero =>
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      apply transR (emptyH (b+1) a t)
      have p := carry_all (a+1) (t+2) (b+1)
      rw [show (a+1)+(t+2) = b+1 by omega] at p
      exact p
    | succ h =>
      apply transR (nonemptyH (b+1) a h t)
      have p := carry_all a (h+t+2) (b+1)
      rw [show a+(h+t+2) = b+1 by omega] at p
      exact p
  · intro eq
    have := congrArg Config.state eq
    contradiction

private theorem trial_result (n a m s r : Nat)
    (hn : a+m = n) (hm : 2 ≤ m) (budget : s+r+1 = n) (spent : s+1 = sumBelow n m) :
    Result n (Q s r 0 a 0 (m-1)) := by
  induction a generalizing m s r with
  | zero =>
    have mn : m = n := by omega
    subst m
    have one := sum_mono n hm
    rw [sum_two] at one
    have short : r < n := by omega
    apply beforeResult (trial_divides s r 0 n (by omega) (by simp))
    have chargePath := drain s r 0 0 (n-1-r)
    rw [show n-1-r+r = n-1 by omega, Nat.zero_add] at chargePath
    apply beforeResult chargePath
    cases r with
    | zero => exact Or.inl ⟨by omega, acceptFinal (s+0) (n-1-0)⟩
    | succ r =>
      apply Or.inr
      refine ⟨by omega, ?_⟩
      have g := restart (s+(r+1)) 0 (r+1) (n-1-(r+1)) (by omega) (by omega)
      rwa [budget] at g
  | succ a ih =>
    by_cases hd : m ∣ n
    · have add : sumBelow n (m+1) = s+1+m := by
        simp [sumBelow, ←spent, show 0 < m by omega, hd]
      apply beforeResult (trial_divides s r (a+1) m (by omega) (hn ▸ hd))
      by_cases fits : m ≤ r
      · have chargePath := pay s (r-m) (a+1) 0 (m-1)
        rw [show m-1+1 = m by omega, show r-m+m = r by omega, Nat.zero_add] at chargePath
        rw [show m-1+1 = m by omega] at chargePath
        apply beforeResult chargePath
        apply beforeResult (advance (s+m) (r-m) a m)
        exact ih (m+1) (s+m) (r-m) (by omega) (by omega) (by omega) (by omega)
      · have chargePath := drain s r (a+1) 0 (m-1-r)
        rw [show m-1-r+r = m-1 by omega, Nat.zero_add] at chargePath
        apply beforeResult chargePath
        have upper := sum_mono n (show m+1 ≤ n by omega)
        apply Or.inr
        refine ⟨by omega, ?_⟩
        have g := restart (s+r) (a+1) r (m-1-r) (by omega) (by omega)
        rwa [budget] at g
    · apply beforeResult (trial_misses s r (a+1) m (by omega) (hn ▸ hd))
      apply beforeResult (advance s r a m)
      apply ih (m+1) s r (by omega) (by omega) budget
      simp [sumBelow, hd, ←spent]

/-- For each n ≥ 3 the machine either halts on a perfect number
or reaches the next candidate after a positive number of steps. -/
theorem one_candidate (n : Nat) (hn : 3 ≤ n) : Result n (start n) := by
  apply trial_result n (n-2) 2 0 (n-1) (by omega) (by decide) (by omega)
  exact (sum_two n).symm

/-- A prefix that already exceeds n, in particular one summing to
n+1, can never spoil the alignment of the next trial series. -/
theorem restart_of_excess (n k : Nat) (hn : 3 ≤ n) (hk : k ≤ n)
    (excess : n < sumBelow n k) : Later (start n) (start (n+2)) := by
  have bound := sum_mono n hk
  rcases one_candidate n hn with ⟨eq, _⟩ | ⟨_, next⟩
  · omega
  · exact next

/-- If the budget reaches zero exactly and a proper divisor is
still to come, the next candidate is also reached correctly. -/
theorem restart_of_early_hit (n k d : Nat) (hn : 3 ≤ n)
    (hit : sumBelow n k = n) (hk : k ≤ d) (hd : d < n)
    (pos : 0 < d) (dvd : d ∣ n) : Later (start n) (start (n+2)) := by
  apply restart_of_excess n (d+1) hn hd
  have bound := sum_mono n hk
  rw [sumBelow, if_pos ⟨pos, dvd⟩]
  omega

/-! ## The unbounded search -/

private theorem time_left {c d : Config} {k t : Nat}
    (arrives : run t (some c) = some d) (halts : run k (some c) = none) :
    t ≤ k ∧ run (k-t) (some d) = none := by
  by_cases le : t ≤ k
  · refine ⟨le, ?_⟩
    have h := run_add t (k-t) (some c)
    rw [show t+(k-t) = k by omega, halts, arrives] at h
    exact h.symm
  · have h := run_add k (t-k) (some c)
    rw [show k+(t-k) = t by omega, arrives, halts, run_none] at h
    contradiction

private theorem witness_of_run (k n : Nat) (hn : 3 ≤ n) (odd : n%2 = 1)
    (halts : run k (some (start n)) = none) :
    ∃ m, 3 ≤ m ∧ m%2 = 1 ∧ sumBelow m m = m := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    rcases one_candidate n hn with ⟨eq, _⟩ | ⟨_, t, pos, reaches⟩
    · exact ⟨n, hn, odd, eq⟩
    · obtain ⟨le, rem⟩ := time_left reaches halts
      exact ih (k-t) (by omega) (n+2) (by omega) (by omega) rem

private theorem halts_of_witness (k n : Nat) (hn : 3 ≤ n) (odd : n%2 = 1)
    (perfect : sumBelow (n+2*k) (n+2*k) = n+2*k) : Halts (start n) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at perfect
    rcases one_candidate n hn with ⟨_, halt⟩ | ⟨ne, _⟩
    · exact halt
    · exact False.elim (ne perfect)
  | succ k ih =>
    rcases one_candidate n hn with ⟨_, halt⟩ | ⟨_, t, _, reaches⟩
    · exact halt
    · apply prefixHalts ⟨t, reaches⟩
      apply ih (n+2) (by omega) (by omega)
      simpa only [show n + 2*(k+1) = n+2 + 2*k by omega] using perfect

/-- The usual list of positive proper divisors, in increasing order. -/
def properDivisors (n : Nat) : List Nat :=
  (List.range n).filter (fun d => decide (0 < d ∧ d ∣ n))

/-- A perfect number is positive and equals the sum of its proper divisors. -/
def Perfect (n : Nat) : Prop := 0 < n ∧ (properDivisors n).sum = n

private theorem sum_append_nat (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem sum_filter (n k : Nat) :
    ((List.range k).filter (fun d => decide (0 < d ∧ d ∣ n))).sum = sumBelow n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, sum_append_nat, ih, sumBelow]
    by_cases h : 0 < k ∧ k ∣ n <;> simp [h]

/-! ## The ordinary tape indexed by the integers

Here the head has an absolute integer position. A transition writes exactly
one cell and changes the position by one. The relation below proves that
the two stacks used for the finite calculations represent this machine. -/

structure TapeConfig where
  state : State
  pos : Int
  tape : Int → Bool

def zeroTape : TapeConfig := ⟨.A, 0, fun _ => false⟩

private def writeAt (f : Int → Bool) (p : Int) (w : Bool) (i : Int) : Bool :=
  if i = p then w else f i

def tapeStep (c : TapeConfig) : Option TapeConfig := do
  let a ← instruction c.state (c.tape c.pos)
  let pos := match a.move with | .L => c.pos-1 | .R => c.pos+1
  return ⟨a.next, pos, writeAt c.tape c.pos a.write⟩

def tapeRun : Nat → Option TapeConfig → Option TapeConfig
  | 0, c => c
  | n+1, c => tapeRun n (c.bind tapeStep)

private def bitAt : Nat → Nat → Bool
  | 0, t => top t
  | n+1, t => bitAt n (pop t)

private structure Represents (c : Config) (e : TapeConfig) : Prop where
  state : e.state = c.state
  head : e.tape e.pos = c.head
  left : ∀ n : Nat, e.tape (e.pos - (↑n+1)) = bitAt n c.left
  right : ∀ n : Nat, e.tape (e.pos + (↑n+1)) = bitAt n c.right

private def Aligned : Option Config → Option TapeConfig → Prop
  | some c, some e => Represents c e
  | none, none => True
  | _, _ => False

private theorem step_represents {c : Config} {e : TapeConfig} (h : Represents c e) :
    Aligned (step c) (tapeStep e) := by
  simp only [step, tapeStep, h.state, h.head]
  cases hi : instruction c.state c.head with
  | none => trivial
  | some a =>
    obtain ⟨w, d, q⟩ := a
    cases d with
    | L =>
      change Represents ⟨q, pop c.left, top c.left, push w c.right⟩
        ⟨q, e.pos-1, writeAt e.tape e.pos w⟩
      constructor
      · rfl
      · change writeAt _ _ _ (e.pos-1) = _
        simpa [writeAt, bitAt, show e.pos-1 ≠ e.pos by omega] using h.left 0
      · intro n
        change writeAt _ _ _ ((e.pos-1)-(↑n+1)) = bitAt n (pop c.left)
        rw [show (e.pos-1)-(↑n+1) = e.pos-((↑(n+1) : Int)+1) by omega]
        simpa only [writeAt, if_neg (show e.pos-((↑(n+1) : Int)+1) ≠ e.pos by omega), bitAt]
          using h.left (n+1)
      · intro n
        change writeAt _ _ _ ((e.pos-1)+(↑n+1)) = bitAt n (push w c.right)
        cases n with
        | zero => simp [writeAt, bitAt]
        | succ k =>
          rw [show (e.pos-1)+((↑(k+1) : Int)+1) = e.pos+(↑k+1) by omega]
          simpa [writeAt, bitAt, show e.pos+(↑k+1) ≠ e.pos by omega] using h.right k
    | R =>
      change Represents ⟨q, push w c.left, top c.right, pop c.right⟩
        ⟨q, e.pos+1, writeAt e.tape e.pos w⟩
      constructor
      · rfl
      · change writeAt _ _ _ (e.pos+1) = _
        simpa [writeAt, bitAt, show e.pos+1 ≠ e.pos by omega] using h.right 0
      · intro n
        change writeAt _ _ _ ((e.pos+1)-(↑n+1)) = bitAt n (push w c.left)
        cases n with
        | zero => simp [writeAt, bitAt]
        | succ k =>
          rw [show (e.pos+1)-((↑(k+1) : Int)+1) = e.pos-(↑k+1) by omega]
          simpa [writeAt, bitAt, show e.pos-(↑k+1) ≠ e.pos by omega] using h.left k
      · intro n
        change writeAt _ _ _ ((e.pos+1)+(↑n+1)) = bitAt n (pop c.right)
        rw [show (e.pos+1)+(↑n+1) = e.pos+((↑(n+1) : Int)+1) by omega]
        simpa only [writeAt, if_neg (show e.pos+((↑(n+1) : Int)+1) ≠ e.pos by omega), bitAt]
          using h.right (n+1)

private theorem run_represents (n : Nat) (c : Option Config) (e : Option TapeConfig)
    (h : Aligned c e) : Aligned (run n c) (tapeRun n e) := by
  induction n generalizing c e with
  | zero => exact h
  | succ n ih =>
    apply ih
    cases c <;> cases e
    · trivial
    · contradiction
    · contradiction
    · exact step_represents h

private theorem initial_represents : Represents blank zeroTape := by
  have hz (n : Nat) : bitAt n 0 = false := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  exact ⟨rfl, rfl, fun n => (hz n).symm, fun n => (hz n).symm⟩

private theorem halt_agrees (n : Nat) :
    tapeRun n (some zeroTape) = none ↔ run n (some blank) = none := by
  have h := run_represents n (some blank) (some zeroTape) initial_represents
  cases hc : run n (some blank) <;> cases he : tapeRun n (some zeroTape) <;> simp_all [Aligned]

/-- Starting in A at coordinate zero with a blank tape. -/
def HaltsFromBlank : Prop := ∃ t : Nat, tapeRun t (some zeroTape) = none

private theorem agrees : HaltsFromBlank ↔ Halts blank :=
  ⟨fun ⟨t, h⟩ => ⟨t, (halt_agrees t).mp h⟩,
   fun ⟨t, h⟩ => ⟨t, (halt_agrees t).mpr h⟩⟩

/-- Halting from blank is equivalent to existence of an odd perfect number. -/
theorem halts_zero_tape_iff :
    HaltsFromBlank ↔ ∃ n : Nat, n%2 = 1 ∧ Perfect n := by
  rw [agrees]
  constructor
  · intro h
    obtain ⟨k, halt⟩ := h
    obtain ⟨t, ht⟩ := startup
    obtain ⟨_, rem⟩ := time_left ht halt
    obtain ⟨m, hm, odd, hit⟩ := witness_of_run (k-t) 3 (by decide) (by decide) rem
    exact ⟨m, odd, by omega, by simpa only [properDivisors, sum_filter] using hit⟩
  · rintro ⟨n, odd, _, eq⟩
    have hn : 3 ≤ n := by
      by_cases h : 3 ≤ n
      · exact h
      · have h1 : n = 1 := by omega
        subst n
        exact False.elim ((by decide : (properDivisors 1).sum ≠ 1) eq)
    simp only [properDivisors, sum_filter] at eq
    obtain ⟨k, form⟩ : ∃ k, n = 3+2*k := ⟨(n-3)/2, by omega⟩
    rw [form] at eq
    exact prefixHalts startup (halts_of_witness k 3 (by decide) (by decide) eq)

#print axioms state_count
#print axioms all_states
#print axioms sole_halt
#print axioms table_code
#print axioms startup_branch
#print axioms startup_steps
#print axioms one_candidate
#print axioms restart_of_excess
#print axioms restart_of_early_hit
#print axioms halts_zero_tape_iff

end OPN23
