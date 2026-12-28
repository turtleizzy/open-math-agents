import Dec28XSExchange

/-! A finite window suffices on centered odd rows without repeated entries. -/
namespace ThreeCubesResearch.XS
namespace Exchange

variable {x y z : Short} {J L : ℕ} {n : ℤ}

structure Centered (x : Short) (J L : ℕ) : Prop where
  odd : x.val J % 2 = 1
  small : ∀ i, J  ≤  i → i  ≤  L → 2*|x.val i| < 2^i

theorem congruent (x : Short) {i : ℕ} (hi : J ≤ i) :
    x.val i ≡ x.val J [ZMOD (2:ℤ)^J] := by
  induction i,hi using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ j hj ih =>
    exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ hj).trans (x.stable j))).symm.trans ih

theorem Centered.parity (h : Centered x J L) (hJ : 2 ≤ J) {i : ℕ} (hi : J ≤ i) :
    x.val i%2=1 := by
  have e : x.val i ≡ x.val J [ZMOD (2:ℤ)] := (congruent x hi).of_dvd
    (dvd_pow_self 2 (by omega))
  unfold Int.ModEq at e
  exact e.trans h.odd

theorem Centered.change (h : Centered x J L) {i : ℕ} (hi : J ≤ i) (hl : i < L) :
    ∃ a : ℤ, |a| ≤ 1 ∧ x.val (i+1)=x.val i+2^i*a := by
  obtain ⟨a,ha⟩ := x.stable i
  have l := h.small i hi hl.le
  have u := h.small (i+1) (by omega) hl
  rw [pow_succ] at u
  have hsd : |x.val (i+1)-x.val i|  <  2^i*2 := (abs_sub _ _).trans_lt (by linarith [abs_nonneg (x.val i)])
  rw [ha,abs_mul,abs_of_pos (pow_pos (by decide : (0:ℤ) < 2) i)] at hsd
  have := lt_of_mul_lt_mul_left hsd (pow_nonneg (by decide : (0:ℤ) ≤ 2) i)
  exact ⟨a,by omega,by omega⟩

theorem anchored (hJ : 2 ≤ J) (hl : J ≤ L)
    (hx : Centered x J L) (hy : Centered y J L) (hz : Centered z J L)
    (nxy : x.val J ≠ y.val J) (nxz : x.val J ≠ z.val J)
    (acc : ∀ i, J ≤ i → i ≤ L → Precise n x y z i (J+1)) :
    x.val L+y.val L+z.val L=x.val J+y.val J+z.val J ∧
    (x.val L=x.val J ∨ x.val J= -y.val J ∨ x.val J= -z.val J) := by
  suffices h : ∀ j, J ≤ j → j ≤ L →
      x.val j+y.val j+z.val j=x.val J+y.val J+z.val J ∧
      (x.val j=x.val J ∨ x.val J= -y.val J ∨ x.val J= -z.val J) from
    h L hl le_rfl
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact fun _ => ⟨rfl,Or.inl rfl⟩
  | succ i hi ih =>
    intro hL
    have il : i ≤ L := by omega
    obtain ⟨s,k⟩ := ih il
    obtain ⟨a,ha,ea⟩ := hx.change hi hL
    obtain ⟨b,hb,eb⟩ := hy.change hi hL
    obtain ⟨c,hc,ec⟩ := hz.change hi hL
    have hdiff : (2:ℤ)^(i+(J+1)) ∣
        (x.val i+2^i*a)^3+(y.val i+2^i*b)^3+(z.val i+2^i*c)^3-
        (x.val i^3+y.val i^3+z.val i^3) := by
      rw [←ea,←eb,←ec]
      have d := (pow_dvd_pow (2:ℤ) (show i+(J+1) ≤ i+1+(J+1) by omega)).trans
        (acc (i+1) (by omega) hL)
      simpa using dvd_sub d (acc i hi il)
    obtain ⟨e,f⟩ := support hJ hi (hx.parity hJ hi) (hy.parity hJ hi) (hz.parity hJ hi)
      (congruent x hi) (congruent y hi) (congruent z hi)
      (hx.small J le_rfl hl) (hy.small J le_rfl hl) (hz.small J le_rfl hl)
      nxy nxz ha hb hc hdiff
    refine ⟨?_,?_⟩
    · rw [ea,eb,ec]
      linear_combination s+(2:ℤ)^i*e
    · rcases f with e'|e'
      · simpa only [ea,e',mul_zero,add_zero] using k
      · exact Or.inr e'

theorem stationary (hJ : 2 ≤ J) (hl : J ≤ L)
    (hx : Centered x J L) (hy : Centered y J L) (hz : Centered z J L)
    (nxy : x.val J ≠ y.val J) (nyz : y.val J ≠ z.val J) (nzx : z.val J ≠ x.val J)
    (acc : ∀ i, J ≤ i → i ≤ L → Precise n x y z i (J+1)) :
    x.val L^3+y.val L^3+z.val L^3=x.val J^3+y.val J^3+z.val J^3 := by
  obtain ⟨total,fx⟩ := anchored hJ hl hx hy hz nxy nzx.symm acc
  have fy := (anchored (n:=n) hJ hl hy hz hx nyz nxy.symm (fun i hi il => by
    obtain ⟨t,ht⟩ := acc i hi il
    exact ⟨t,by linear_combination ht⟩)).2
  have fz := (anchored (n:=n) hJ hl hz hx hy nzx nyz.symm (fun i hi il => by
    obtain ⟨t,ht⟩ := acc i hi il
    exact ⟨t,by linear_combination ht⟩)).2
  by_cases xy : x.val J= -y.val J
  · have ez : z.val L=z.val J := by omega
    have ex : x.val L= -y.val L := by omega
    rw [xy,ez,ex]
    ring
  by_cases yz : y.val J= -z.val J
  · have ex : x.val L=x.val J := by omega
    have ey : y.val L= -z.val L := by omega
    rw [yz,ex,ey]
    ring
  by_cases zx : z.val J= -x.val J
  · have ey : y.val L=y.val J := by omega
    have ez : z.val L= -x.val L := by omega
    rw [zx,ey,ez]
    ring
  rw [show x.val L=x.val J by omega,show y.val L=y.val J by omega,show z.val L=z.val J by omega]

theorem window (hJ : 2 ≤ J) (hn : |n|  <  2^(3*J))
    (hx : Centered x J (2*J)) (hy : Centered y J (2*J)) (hz : Centered z J (2*J))
    (nxy : x.val J ≠ y.val J) (nyz : y.val J ≠ z.val J) (nzx : z.val J ≠ x.val J)
    (acc : ∀ i, J ≤ i → i ≤ 2*J → Precise n x y z i (J+1)) :
    x.val J^3+y.val J^3+z.val J^3=n := by
  have hl : J ≤ 2*J := by omega
  have e := stationary hJ hl hx hy hz nxy nyz nzx acc
  have d := acc (2*J) hl le_rfl
  unfold Precise at d
  rw [e, show 2*J+(J+1)=3*J+1 by omega,pow_succ] at d
  have bound (u : Short) (hu : Centered u J (2*J)) : 8*|u.val J^3|  <  2^(3*J) := by
    have hh := pow_lt_pow_left₀ (hu.small J le_rfl hl)
      (mul_nonneg (by decide) (abs_nonneg _)) (by decide : (3:ℕ) ≠ 0)
    rw [mul_pow,← pow_mul,Nat.mul_comm J] at hh
    rw [abs_pow]
    exact hh
  apply sub_eq_zero.mp
  apply divisibility d
  refine (abs_sub _ _).trans_lt ?_
  have a := abs_add_le (x.val J^3+y.val J^3) (z.val J^3)
  have b := abs_add_le (x.val J^3) (y.val J^3)
  linarith [bound x hx,bound y hy,bound z hz,abs_nonneg n]

#print axioms stationary
#print axioms window
end Exchange
end ThreeCubesResearch.XS
