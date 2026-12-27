import RadoNumbers.DPLStructure

/-! The one-point test. Indices and endpoints use the notation of Proposition 1. -/
namespace RadoNumbers

def PairAt (N D : ℕ) (χ : ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ j, 1 ≤ j ∧ j + D ≤ N - 1 ∧ χ j = c ∧ χ (j + D) = c

def TopBlock (b D : ℕ) (χ : ℕ → ℕ) (c : ℕ) : Prop :=
  PairAt (b * D) D χ c ∨
  (∃ d, 1 ≤ d ∧ d < D ∧ χ (b * d) = c ∧ χ (b * D - d) = c) ∨
  χ (b * D - D) = c

private theorem prefix_free {b N : ℕ} {χ : ℕ → ℕ}
    (h : AvoidsMonoSolution b N χ) : AvoidsMonoSolution b (N-1) χ := by
  rintro ⟨x,y,z,hx,hy,hz,t,u,v⟩
  exact h ⟨x,y,z,by omega,by omega,by omega,t,u,v⟩

private theorem prefix_valid {N k : ℕ} {χ : ℕ → ℕ}
    (h : IsValidColoring N k χ) : IsValidColoring (N-1) k χ :=
  fun m hm hn => h m hm (by omega)

theorem one_point_test {b D : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ D)
    (χ : ℕ → ℕ) (h : AvoidsMonoSolution b (b * D - 1) χ) :
    HasMonoSolution b (b * D) χ ↔ TopBlock b D χ (χ (b * D)) := by
  have hb' : 1 ≤ b := by omega
  have big : D < b * D := by nlinarith
  rw [mono_solution_characterization hb']
  constructor
  · rintro ⟨d,y,h1,h2,h3,h4,h5,h6,h7⟩
    by_cases eq : b * d = b * D
    · have he : d = D := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) eq
      subst d
      by_cases hz : D + y = b * D
      · right; right
        rw [show b * D - D = y by omega]
        exact h6.symm
      · left
        exact ⟨y,h2,by omega,h6.symm,by rw [Nat.add_comm]; exact (h6.trans h7).symm⟩
    · have lt : d < D := by
        by_contra! hge
        have := Nat.mul_le_mul_left b hge
        omega
      have hz : d + y = b * D := by
        by_contra hz
        apply h
        exact (mono_solution_characterization hb' χ).mpr
          ⟨d,y,h1,h2,by omega,by omega,by omega,h6,h7⟩
      right; left
      rw [hz] at h7
      exact ⟨d,h1,lt,h6.trans h7,by rw [show b * D - d = y by omega]; exact h7⟩
  · rintro (⟨j,hj,hj',hu,hv⟩ | ⟨d,h1,h2,hu,hv⟩ | hl)
    · exact ⟨D,j,hd,hj,le_rfl,by omega,by omega,hu.symm,by rw [Nat.add_comm,hu,hv]⟩
    · have hle : b * d ≤ b * D := Nat.mul_le_mul_left b h2.le
      exact ⟨d,b*D-d,h1,by omega,hle,by omega,by omega,hu.trans hv.symm,
        by rw [show d + (b*D-d) = b*D by omega]; exact hv⟩
    · exact ⟨D,b*D-D,hd,by omega,le_rfl,by omega,by omega,hl.symm,
        by rw [show D + (b*D-D) = b*D by omega]; exact hl⟩

def BlocksAll (b k D : ℕ) : Prop :=
  ∀ χ, IsValidColoring (b*D-1) k χ → AvoidsMonoSolution b (b*D-1) χ →
    ∀ c, c < k → TopBlock b D χ c

theorem upper_iff_blocks {b D k : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ D) :
    RadoNumberAtMost b k (b*D) ↔ BlocksAll b k D := by
  have big : D < b * D := by nlinarith
  constructor
  · intro upper χ hv ha c hc
    let f : ℕ → ℕ := fun i => if i = b*D then c else χ i
    have old (i : ℕ) (hi : i < b*D) : f i = χ i := if_neg hi.ne
    have vf : IsValidColoring (b*D) k f := by
      intro i hi hn
      rcases hn.eq_or_lt with he | he
      · subst i; simpa [f] using hc
      · rw [old i he]; exact hv i hi (by omega)
    have af : AvoidsMonoSolution b (b*D-1) f := by
      rintro ⟨x,y,z,hx,hy,hz,t,u,v⟩
      rw [old x (by omega),old y (by omega)] at u
      rw [old y (by omega),old z (by omega)] at v
      exact ha ⟨x,y,z,hx,hy,hz,t,u,v⟩
    have blocked := (one_point_test hb hd f af).mp (upper f vf)
    rw [show f (b*D) = c by simp [f]] at blocked
    rcases blocked with ⟨j,h1,h2,u,v⟩ | ⟨d,h1,h2,u,v⟩ | hl
    · rw [old j (by omega)] at u
      rw [old (j+D) (by omega)] at v
      exact Or.inl ⟨j,h1,h2,u,v⟩
    · rw [old (b*d) (Nat.mul_lt_mul_of_pos_left h2 (by omega))] at u
      rw [old (b*D-d) (by omega)] at v
      exact Or.inr (Or.inl ⟨d,h1,h2,u,v⟩)
    · rw [old (b*D-D) (by omega)] at hl
      exact Or.inr (Or.inr hl)
  · intro h χ hv
    by_contra hfree
    have ha := prefix_free hfree
    exact hfree ((one_point_test hb hd χ ha).mpr
      (h χ (prefix_valid hv) ha _ (hv _ (by omega) le_rfl)))

private theorem power_top {b k : ℕ} (hk : 1 ≤ k) : b^k = b * b^(k-1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, Nat.mul_comm]

theorem binary_dpp_fails (k : ℕ) (hk : 1 ≤ k) : ¬ DistancePairProperty 2 k := by
  intro h
  obtain ⟨j,h1,h2,hval,_⟩ := h (bAdicVal 2)
    (bAdicVal_isValidColoring (by decide : 2 ≤ 2))
    (bAdicVal_avoidsMono (by decide : 2 ≤ 2) _) (k-1) (by omega)
  obtain ⟨u,hu,_,he⟩ := (bAdicVal_eq_iff_factorization (by decide : 2 ≤ 2) h1 (k-1)).mp hval
  have hmin : 2^(k-1) ≤ j := by
    rw [he]; exact Nat.le_mul_of_pos_right _ hu
  rw [power_top (b := 2) hk] at h2
  omega

end RadoNumbers
