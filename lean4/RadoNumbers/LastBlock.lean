import RadoNumbers.Basic

/-! Lift an avoiding coloring of [m-1] to [b*m-1], including the last b-1 points. -/
namespace RadoNumbers

def blockLift (b k : ℕ) (χ : ℕ → ℕ) (n : ℕ) : ℕ :=
  if b ∣ n then χ (n / b) else k

private theorem index_in_range {b m n : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hlt : n ≤ b*m-1) (hd : b ∣ n) :
    1 ≤ n / b ∧ n / b ≤ m-1 := by
  have pos : 0 < b := by omega
  have top : 0 < b*m := Nat.mul_pos pos hm
  obtain ⟨d,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ pos]
  constructor
  · by_contra! h
    rw [show d = 0 by omega, Nat.mul_zero] at hn
    omega
  · by_contra! h
    have := Nat.mul_le_mul_left b (show m ≤ d by omega)
    omega

theorem last_block_lift {b k m : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h : RadoNumberAtLeast b k m) : RadoNumberAtLeast b (k+1) (b*m) := by
  obtain ⟨χ,hv,ha⟩ := h
  have pos : 0 < b := by omega
  have old (n : ℕ) (hn : 1 ≤ n) (hlt : n ≤ b*m-1) (hd : b ∣ n) :
      blockLift b k χ n < k := by
    obtain ⟨u,v⟩ := index_in_range hb hm hn hlt hd
    rw [blockLift, if_pos hd]
    exact hv _ u v
  refine ⟨blockLift b k χ, ?_, ?_⟩
  · intro n hn hlt
    by_cases hd : b ∣ n
    · exact Nat.lt_succ_of_lt (old n hn hlt hd)
    · simp [blockLift,hd]
  · rintro ⟨x,y,z,ux,uy,uz,⟨px,py,pz,eq⟩,xy,yz⟩
    have dx : b ∣ x := by
      have hx : x = b * (z-y) := by rw [Nat.mul_sub]; omega
      exact ⟨z-y,hx⟩
    have hx := old x px ux dx
    have dy : b ∣ y := by
      by_contra nh
      rw [xy,blockLift,if_neg nh] at hx
      exact (lt_irrefl k) hx
    have dz : b ∣ z := by
      by_contra nh
      rw [xy,yz,blockLift,if_neg nh] at hx
      exact (lt_irrefl k) hx
    obtain ⟨p1,u1⟩ := index_in_range hb hm px ux dx
    obtain ⟨p2,u2⟩ := index_in_range hb hm py uy dy
    obtain ⟨p3,u3⟩ := index_in_range hb hm pz uz dz
    have e : x/b + b*(y/b) = b*(z/b) := by
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [Nat.mul_add, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dy, Nat.mul_div_cancel' dz]
      exact eq
    simp only [blockLift,if_pos dx,if_pos dy,if_pos dz] at xy yz
    exact ha ⟨x/b,y/b,z/b,u1,u2,u3,⟨p1,p2,p3,e⟩,xy,yz⟩

theorem last_block_tower {b k m : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h : RadoNumberAtLeast b k m) (r : ℕ) :
    RadoNumberAtLeast b (k+r) (b^r*m) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    have hpos : 0 < b := by omega
    have npos : 1 ≤ b^r*m := Nat.mul_pos (pow_pos hpos _) hm
    have step := last_block_lift hb (show 1 ≤ k+r by omega) npos ih
    rw [pow_succ', Nat.mul_assoc, ← Nat.add_assoc]
    exact step

end RadoNumbers
