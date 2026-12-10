import Mathlib

/-- A classical pattern is realized by a strictly increasing assignment of its ranks
    whose resulting word occurs as a subsequence. -/
def ERZ42Occurs (pattern word : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ i, 1 ≤ i → i < ranks → value i < value (i + 1)) ∧
    (∀ i, 1 ≤ i → i ≤ ranks → value i ∈ word) ∧
    (pattern.map value).Sublist word

def ERZ42Patterns : List (List ℕ) :=
  [[1,2,3], [1,3,2], [2,1,3], [2,3,1], [3,1,2], [3,2,1]]

/-- All forbidden sets with at least three distinct length-three patterns. -/
def ERZ42Bases : Finset (Finset (List ℕ)) :=
  ERZ42Patterns.toFinset.powerset.filter (fun P => 3 ≤ P.card)

/-- Patterns in a fixed order for taking their complements. -/
def ERZ42PatternList (P : Finset (List ℕ)) : List (List ℕ) :=
  ERZ42Patterns.filter (fun p => decide (p ∈ P))

/-- Finite table for bases containing both 123 and 321. -/
def ERZ42FiniteCoefficient (P : Set (List ℕ)) [DecidablePred (· ∈ P)] (n k : ℕ) : ℕ :=
  match n with
  | 0 | 1 => if 0 = k then 1 else 0
  | 2 => if 0 = k then 2 else 0
  | 3 =>
    (if [1,3,2] ∉ P ∧ 0 = k then 1 else 0) +
    (if [2,1,3] ∉ P ∧ 0 = k then 1 else 0) +
    (if [2,3,1] ∉ P ∧ 1 = k then 1 else 0) +
    (if [3,1,2] ∉ P ∧ 1 = k then 1 else 0)
  | 4 =>
    (if ([1,3,2] ∉ P ∧ [2,1,3] ∉ P) ∧ 0 = k then 1 else 0) +
    (if ([2,3,1] ∉ P ∧ [3,1,2] ∉ P) ∧ 1 = k then 1 else 0)
  | _ => 0

/-- A boundary between adjacent positive block sizes contributes one when their sum is at least three. -/
def ERZ42Edge (prev : Option ℕ) (j : ℕ) : ℕ :=
  match prev with
  | none => 0
  | some i => if 3 ≤ i + j then 1 else 0

def ERZ42Choices (bound n k : ℕ) (prev : Option ℕ) : Finset ℕ :=
  (Finset.Icc 1 (min bound n)).filter (fun j => ERZ42Edge prev j ≤ k)

/-- Recurrence for compositions with fixed bounds, remaining length and remaining score. -/
def ERZ42WeightedCoefficient : List ℕ → ℕ → ℕ → Option ℕ → ℕ
  | [], n, k, _ => if n = 0 ∧ k = 0 then 1 else 0
  | bound :: bounds, n, k, prev =>
      ∑ j ∈ ERZ42Choices bound n k prev,
        ERZ42WeightedCoefficient bounds (n - j) (k - ERZ42Edge prev j) (some j)

def ERZ42PartBound (n m : ℕ) (forbid123 forbid312 forbid231 : Bool) (i : ℕ) : ℕ :=
  if (forbid312 = true ∧ 0 < i) ∨ (forbid231 = true ∧ i + 1 < m) then 1
  else if forbid123 then 2 else n

def ERZ42Bounds (n m : ℕ) (forbid123 forbid312 forbid231 : Bool) : List ℕ :=
  List.ofFn (fun i : Fin m => ERZ42PartBound n m forbid123 forbid312 forbid231 i)

def ERZ42Lengths (n : ℕ) (forbid321 : Bool) : Finset ℕ :=
  Finset.range ((if forbid321 then min n 2 else n) + 1)

def ERZ42SkewCoefficient (forbid321 forbid123 forbid312 forbid231 : Bool) (n k : ℕ) : ℕ :=
  ∑ m ∈ ERZ42Lengths n forbid321,
    ERZ42WeightedCoefficient (ERZ42Bounds n m forbid123 forbid312 forbid231) n k none

def ERZ42Complement (n : ℕ) (p : List ℕ) : List ℕ :=
  p.map (fun v => n + 1 - v)

def ERZ42LayeredCoefficient (patterns : List (List ℕ)) (n k : ℕ) : ℕ :=
  if k = 0 then
    let cp := patterns.map (ERZ42Complement 3)
    ∑ j ∈ Finset.range (n + 1),
      ERZ42SkewCoefficient (cp.contains [3, 2, 1]) (cp.contains [1, 2, 3])
        (cp.contains [3, 1, 2]) (cp.contains [2, 3, 1]) n j
  else 0

def ERZ42RemainingFrequency (n k : ℕ) : ℕ := if k = 0 then 2 else if k = 1 then n - 2 else 0

/-- The remaining bases have the same distribution. -/
def ERZ42RemainingCoefficient (n k : ℕ) : ℕ :=
  if n ≤ 1 then if k = 0 then 1 else 0
  else ERZ42RemainingFrequency n k

/-- Explicit coefficient for each eligible basis, in the stated priority order. -/
def ERZ42Coefficient (P : Finset (List ℕ)) (n k : ℕ) : ℕ :=
  if [1, 2, 3] ∈ P ∧ [3, 2, 1] ∈ P then ERZ42FiniteCoefficient (P : Set (List ℕ)) n k
  else if [2, 3, 1] ∈ P ∧ [3, 1, 2] ∈ P then ERZ42LayeredCoefficient (ERZ42PatternList P) n k
  else if [1, 3, 2] ∈ P ∧ [2, 1, 3] ∈ P then
    ERZ42SkewCoefficient (decide ([3, 2, 1] ∈ P)) (decide ([1, 2, 3] ∈ P))
      (decide ([3, 1, 2] ∈ P)) (decide ([2, 3, 1] ∈ P)) n k
  else ERZ42RemainingCoefficient n k

/-- The number of avoiders having exactly k adjacent descending gaps of size at least two. -/
noncomputable def ERZ42Frequency (P : Set (List ℕ)) (n k : ℕ) : ℕ :=
  {w : List ℕ | w.Perm (List.range' 1 n) ∧
    (∀ p ∈ P, ¬ ERZ42Occurs p w) ∧
    w.consecutivePairs.countP (fun pair => decide (pair.2 + 1 < pair.1)) = k}.ncard

/-- Elizalde, Rivera and Zhuang, Problem 4.2, in explicit coefficient form. -/
def wishpool_target_prop : Prop :=
  ∀ (P : Set (List ℕ)), (∀ p ∈ P, p.Perm (List.range' 1 3)) → 3 ≤ P.ncard →
    ∃ Q ∈ ERZ42Bases, (Q : Set (List ℕ)) = P ∧
      ∀ n k : ℕ, ERZ42Frequency P n k = ERZ42Coefficient Q n k
