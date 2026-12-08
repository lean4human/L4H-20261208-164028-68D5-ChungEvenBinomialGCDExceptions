import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Choose.Factorization

/-- The maximum prime power at most n, with prime base p and positive exponent e. -/
def chungMaxPrimePower (n P p e : ℕ) : Prop :=
  p.Prime ∧ 0 < e ∧ P = p ^ e ∧ P ≤ n ∧
    ∀ q f : ℕ, q.Prime → 0 < f → q ^ f ≤ n → q ^ f ≤ P

/-- Indices coprime to n in Chung's strict central band. -/
def chungCentralIndices (n P : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => n - P < k ∧ k < P ∧ n.Coprime k

/-- Chung's finite set of central coprime binomial coefficients. -/
def chungCentralCoprimeCoefficients (n P : ℕ) : Finset ℕ :=
  (chungCentralIndices n P).image (Nat.choose n)

/-- Number of base-q carries when adding k and n - k. -/
def chungCarryCount (n k q : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log q n + 1)).filter fun i =>
    q ^ i ≤ k % q ^ i + (n - k) % q ^ i).card

/-- Expected q-exponent, computed from n and the distinguished prime p. -/
def chungCarryTarget (n p q : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log q n + 1)).filter fun i => q ^ i ∣ n).card +
    if q = p then 1 else 0

/-- The least carry count attains the expected exponent for each prime at most n. -/
def chungCarryTargetsMatch (n P p : ℕ) : Prop :=
  ∀ q ∈ Finset.range (n + 1), q.Prime →
    (∀ k ∈ chungCentralIndices n P, chungCarryTarget n p q ≤ chungCarryCount n k q) ∧
    (∃ k ∈ chungCentralIndices n P, chungCarryCount n k q ≤ chungCarryTarget n p q)

/-- A finite test in terms of the digits of n, k, and n - k. -/
def chungDigitException (n P p : ℕ) : Bool :=
  haveI : Decidable (chungCarryTargetsMatch n P p) := by
    unfold chungCarryTargetsMatch
    infer_instance
  !decide (chungCarryTargetsMatch n P p)

/-- Chung, arXiv:2612.11603v1, §5, p. 11, Problem, first clause. -/
def wishpool_target_prop : Prop :=
  ∀ n P p e : ℕ, 2 ≤ n → Even n → ¬ IsPrimePow n → chungMaxPrimePower n P p e →
    ((chungCentralCoprimeCoefficients n P).gcd id ≠ n * p ↔
      chungDigitException n P p = true)
