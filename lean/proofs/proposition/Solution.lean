import Target

private theorem chung_index_le {n P k : ℕ} (hk : k ∈ chungCentralIndices n P) : k ≤ n :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

private theorem chung_choose_ne_zero {n P k : ℕ} (hk : k ∈ chungCentralIndices n P) :
    n.choose k ≠ 0 :=
  (Nat.choose_pos (chung_index_le hk)).ne'

private theorem chung_carry_count {n P k q : ℕ} (hk : k ∈ chungCentralIndices n P)
    (hq : q.Prime) : (n.choose k).factorization q = chungCarryCount n k q :=
  Nat.factorization_choose hq (chung_index_le hk) (Nat.lt_succ_self _)

private theorem chung_expected_factorization {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hq : q.Prime) : (n * p).factorization q = chungCarryTarget n p q := by
  unfold chungCarryTarget
  rw [← Nat.factorization_eq_card_pow_dvd_of_lt hq (Nat.pos_of_ne_zero hn)
    (Nat.lt_pow_succ_log_self hq.one_lt n)]
  by_cases h : q = p
  · subst q
    simp [Nat.factorization_mul hn hp.ne_zero, hp.factorization]
  · simp [Nat.factorization_mul hn hp.ne_zero, hp.factorization, h]

private theorem chung_gcd_eq_iff {n P p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ≤ n) :
    (chungCentralCoprimeCoefficients n P).gcd id = n * p ↔ chungCarryTargetsMatch n P p := by
  have hn0 : n ≠ 0 := by omega
  have hnp0 : n * p ≠ 0 := mul_ne_zero hn0 hp.ne_zero
  let s := chungCentralIndices n P
  let g := s.gcd (Nat.choose n)
  have hg : (chungCentralCoprimeCoefficients n P).gcd id = g :=
    Finset.gcd_eq_gcd_image.symm
  rw [hg]
  constructor
  · intro heq q _ hq
    have hdiv (k : ℕ) (hk : k ∈ s) : n * p ∣ n.choose k :=
      heq ▸ Finset.gcd_dvd hk
    constructor
    · intro k hk
      rw [← chung_expected_factorization hn0 hp hq, ← chung_carry_count hk hq]
      exact Nat.factorization_le_factorization_of_dvd_right (hdiv k hk) hnp0
        (chung_choose_ne_zero hk)
    · by_contra hnone
      have hexcess : q ^ ((n * p).factorization q + 1) ∣ g := by
        apply Finset.dvd_gcd
        intro k hk
        apply (hq.pow_dvd_iff_le_factorization (chung_choose_ne_zero hk)).mpr
        rw [chung_expected_factorization hn0 hp hq, chung_carry_count hk hq]
        exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun hbound => hnone ⟨k, hk, hbound⟩))
      rw [heq] at hexcess
      exact (Nat.pow_succ_factorization_not_dvd hnp0 hq) hexcess
  · intro hmatch
    obtain ⟨k₀, hk₀, _⟩ := (hmatch 2 (Finset.mem_range.mpr (by omega)) Nat.prime_two).2
    have hg0 : g ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨k₀, hk₀, chung_choose_ne_zero hk₀⟩
    apply Nat.dvd_antisymm
    · apply (Nat.factorization_prime_le_iff_dvd hg0 hnp0).mp
      intro q hq
      by_cases hqn : q ≤ n
      · obtain ⟨k, hk, hbound⟩ := (hmatch q (Finset.mem_range.mpr (by omega)) hq).2
        rw [← chung_expected_factorization hn0 hp hq, ← chung_carry_count hk hq] at hbound
        exact (Nat.factorization_le_factorization_of_dvd_right (Finset.gcd_dvd hk) hg0
          (chung_choose_ne_zero hk)).trans hbound
      · have hle := Nat.factorization_le_factorization_of_dvd_right (Finset.gcd_dvd hk₀) hg0
          (chung_choose_ne_zero hk₀) (a := q)
        rw [Nat.factorization_choose_eq_zero_of_lt (Nat.lt_of_not_ge hqn)] at hle
        exact hle.trans (Nat.zero_le _)
    · apply Finset.dvd_gcd
      intro k hk
      apply (Nat.factorization_prime_le_iff_dvd hnp0 (chung_choose_ne_zero hk)).mp
      intro q hq
      rw [chung_expected_factorization hn0 hp hq, chung_carry_count hk hq]
      by_cases hqn : q ≤ n
      · exact (hmatch q (Finset.mem_range.mpr (by omega)) hq).1 k hk
      · have hnq := Nat.lt_of_not_ge hqn
        have hqp : q ≠ p := by omega
        rw [← chung_expected_factorization hn0 hp hq]
        simp [Nat.factorization_mul hn0 hp.ne_zero, hp.factorization,
          Nat.factorization_eq_zero_of_lt hnq, hqp]

theorem wishpool_solution : wishpool_target_prop := by
  intro n P p e hn _ _ hmax
  have hp : p.Prime := hmax.1
  have hpow : p ≤ p ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hmax.2.1
  have hpn : p ≤ n := hpow.trans (hmax.2.2.1 ▸ hmax.2.2.2.1)
  simp only [chungDigitException, Bool.not_eq_true', decide_eq_false_iff_not]
  exact not_congr (chung_gcd_eq_iff hn hp hpn)
