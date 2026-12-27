import RadoNumbers.OnePoint

namespace RadoNumbers

theorem omitted_block_iff_pair {b D c : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ D)
    (div : b ∣ D) (χ : ℕ → ℕ)
    (miss : ∀ d, 1 ≤ d → d ≤ D-1 → χ (b*d) ≠ c) :
    TopBlock b D χ c ↔ PairAt (b*D) D χ c := by
  obtain ⟨t,ht⟩ := div
  have hp : 1 ≤ t := by
    by_contra! he
    rw [show t = 0 by omega, Nat.mul_zero] at ht
    omega
  have lt : t < D := by nlinarith
  constructor
  · rintro (h | ⟨d,h1,h2,h3,_⟩ | h)
    · exact h
    · exact (miss d h1 (by omega) h3).elim
    · have eq : b*(D-t) = b*D-D := by rw [Nat.mul_sub, ← ht]
      exact (miss (D-t) (by omega) (by omega) (by rw [eq]; exact h)).elim
  · exact Or.inl

theorem upper_implies_omitted_pairs {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hu : RadoNumberAtMost b k (b^k)) : OmittedPairHyp b k := by
  have eq : b^k = b*b^(k-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ, Nat.mul_comm]
  have hp : 1 ≤ b^(k-1) := Nat.one_le_pow _ _ (by omega)
  have div : b ∣ b^(k-1) := dvd_pow_self _ (by omega)
  intro χ hv ha c hc miss
  rw [eq] at hu hv ha ⊢
  exact (omitted_block_iff_pair hb hp div χ miss).mp
    ((upper_iff_blocks hb hp).mp hu χ hv ha c hc)

theorem keep_omission {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hPrefix : CompressionHyp b k) (pairs : OmittedPairHyp b k) :
    CascadeCompressionHyp b k := by
  intro χ hv ha
  have pv : IsValidColoring (b^k-1) k χ := fun i hi hn => hv i hi (by omega)
  have pa : AvoidsMonoSolution b (b^k-1) χ := by
    rintro ⟨x,y,z,hx,hy,hz,t,u,v⟩
    exact ha ⟨x,y,z,by omega,by omega,by omega,t,u,v⟩
  obtain ⟨c,hc,miss⟩ := hPrefix χ pv pa
  refine ⟨c,hc,?_⟩
  intro d h1 h2
  rcases h2.eq_or_lt with eq | lt
  · subst d
    intro same
    obtain ⟨j,hj,hn,u,v⟩ := pairs χ pv pa c hc miss
    have e : b^k = b*b^(k-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ, Nat.mul_comm]
    have hp : 1 ≤ b^(k-1) := Nat.one_le_pow _ _ (by omega)
    have hn' : 1 ≤ b^k := Nat.one_le_pow _ _ (by omega)
    apply ha
    apply (mono_solution_characterization (show 1 ≤ b by omega) χ).mpr
    exact ⟨b^(k-1), j, hp, hj, e.ge, by omega, by omega, same.trans u.symm,
      by rw [Nat.add_comm]; exact u.trans v.symm⟩
  · exact miss d h1 (by omega)

theorem exact_iff_omitted_pairs {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (previous : RadoNumberAtMost b (k-1) (b^(k-1))) (hPrefix : CompressionHyp b k) :
    IsRadoNumber b k (b^k) ↔ OmittedPairHyp b k := by
  constructor
  · exact fun h => upper_implies_omitted_pairs hb hk h.2
  · intro h
    exact ⟨thm_lower b k hb (by omega), cascade_step b k hb hk previous
      (keep_omission hb hk hPrefix h)⟩

end RadoNumbers
