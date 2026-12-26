import Dec26NormSplit

/-! Cancellation in the linked quadratic factor. A primitive pair cannot
simultaneously be integral at two and at three, and the latter test is
unnecessary if a is a unit at three. -/
namespace ThreeCubesResearch.NormParity

theorem normalized_contradiction {d u r b g i L l v : ℤ}
    (hd : 0<d) (hu : u≠0) (hb : 0<b) (hg : 0<g) (hi : 0 < i) (hl : 0 < L)
    (split : d=i^2*L) (lu : L∣u) (ur : IsCoprime u r) (ub : IsCoprime u b)
    (p3 : IsCoprime (d*u+d*r*b) 3) (hk : (3*(d*u)*b)%4=3)
    (hq : ((d*u)^2-d*r*b*(d*u)+(d*r*b)^2)%4=3)
    (e : (v^2-(d*r)^3)*b^3*g^2=(d*u)^3*g^2+3*(d*u)*l^2) : False := by
  have hq' : 0<u^2-r*b*u+(r*b)^2 := by
    nlinarith [sq_nonneg (2*r*b-u), sq_pos_of_ne_zero hu]
  have hm : (3*u*b*L)%4=3 := by
    apply remove_square_mod4 (d:=i)
    rw [split] at hk
    rw [show i^2*(3*u*b*L)=3*(i^2*L*u)*b by ring]
    exact hk
  have hn : (u^2-r*b*u+(r*b)^2)%4=3 := by
    apply remove_square_mod4 (d:=d)
    rw [show d^2*(u^2-r*b*u+(r*b)^2)=(d*u)^2-d*r*b*(d*u)+(d*r*b)^2 by ring]
    exact hq
  have hs : IsCoprime (u+r*b) 3 := by
    rw [mul_assoc d,← mul_add] at p3
    exact p3.of_mul_left_right
  have hr : IsCoprime (u+r*b) u := by
    simpa [add_comm] using (ur.mul_right ub).symm.add_mul_right_left 1
  have hrk := (hs.mul_right hr).mul_right (ub.add_mul_right_left r)
  have dl : L ∣ 3*u*b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right lu _) _
  have dg : d*i*g ≠ 0 := by positivity
  apply no_linked_norm_mul (K:=3*u*b) (b:=b) (x:=v*b^2*g) (y:=i*l)
    (by positivity) hl dl hq' hm hn hrk (ur.add_mul_left_left b)
    (dvd_mul_left _ _) (by ring) dg
  rw [split] at e ⊢
  linear_combination b*e

theorem impossible_midpoint {a c b g l v : ℤ}
    (hc : c≠0) (hb : 0<b) (hg : 0<g) (cb : IsCoprime c b)
    (ha : a%4=2 ∨ a%4=3) (hv : (v^2-a^3)%4=1) (v3 : ¬ 3∣v) (ac : IsCoprime v a)
    (ho : ¬ 2∣b*g) (ok : ¬ 3∣a ∨ ¬ 3∣b*g)
    (prim : IsCoprime (c*g+l) (b*g))
    (e : (v^2-a^3)*b^3*g^2=c^3*g^2+3*c*l^2) : False := by
  have ma : IsCoprime (v^2-a^3) a := by
    rw [pow_succ a 2, sub_eq_add_neg, ← neg_mul]
    exact ac.pow_left.add_mul_right_left _
  obtain ⟨d,u,r,hd,hu,ur,du,dr⟩ := split_signed hc a
  have dc : d ∣ c := ⟨_,du⟩
  have da : d ∣ a := ⟨_,dr⟩
  have dh := (ma.symm.of_isCoprime_of_dvd_left da).mul_right
    ((cb.of_isCoprime_of_dvd_left dc).pow_right (n:=3))
  have eq : (v^2-a^3)*b^3*g^2=d*u*(c^2*g^2+3*l^2) := by
    rw [← du]; linear_combination e
  have dg : d ∣ g^2 := dh.dvd_of_dvd_mul_left (by
    rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_right d _) _)
  have p : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have d3 : ¬ 3∣d := fun h => ok.elim (fun na => na (dvd_trans h da))
    (fun nt => nt (dvd_mul_of_dvd_right (p.dvd_of_dvd_pow (dvd_trans h dg)) _))
  have hl : IsCoprime d l := by
    have hkl := (prim.pow_right (n:=2)).of_isCoprime_of_dvd_right
      (show d∣(b*g)^2 by rw [mul_pow]; exact dvd_mul_of_dvd_right dg _)
    rw [du,mul_assoc,add_comm] at hkl
    exact hkl.of_add_mul_left_left.symm
  have de : IsCoprime d (c^2*g^2+3*l^2) := by
    have aux := (p.coprime_iff_not_dvd.mpr d3).symm.mul_right (hl.pow_right (n:=2))
    obtain ⟨z,hz⟩ := dvd_mul_of_dvd_right dg (c^2)
    rw [hz,add_comm]
    exact aux.add_mul_left_right z
  obtain ⟨i,L,hi,hL,dL,lu⟩ := extract_square hd hg dh de eq
  have ac3 : 3∣a → 3∣c → False := by
    intro h1 h2
    rw [du] at h2
    rw [dr] at h1
    exact p.not_isUnit (ur.isUnit_of_dvd' ((p.dvd_or_dvd h2).resolve_left d3)
      ((p.dvd_or_dvd h1).resolve_left d3))
  have pm : 3∣g → 3∣l → False := fun hg hl => p.not_isUnit (prim.isUnit_of_dvd'
    (dvd_add (dvd_mul_of_dvd_right hg _) hl) (dvd_mul_of_dvd_right hg _))
  have h3 := cubethree ac3 cb v3 pm e
  obtain ⟨hk,hq⟩ := mod4 ha hv ho e
  rw [du,dr] at h3 hq e
  rw [du] at hk cb
  exact normalized_contradiction hd hu hb hg hi hL dL lu ur cb.of_mul_left_right h3 hk hq e

end ThreeCubesResearch.NormParity
