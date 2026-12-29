import Dec29ICNTorusLift

/-! The group obstruction to a norm from a nontrivial constant pure cubic extension. -/
namespace ThreeCubesResearch.ICN.Torus.Lift

/-- In the application S is the cubic Galois generator over the Eisenstein field,
T is complex conjugation, and J is the elliptic automorphism multiplying u by ω.
The hypotheses about fixed points express rational-point and 3-torsion facts. -/
theorem constant_obstruction {A : Type*} [AddCommGroup A] (S T J : A →+ A)
    (TT : ∀ x, T (T x)=x) (JJJ : ∀ x, J (J (J x))=x)
    (STS : ∀ x, S (T (S x))=T x) (SJ : ∀ x, S (J x)=J (S x))
    (TJ : ∀ x, T (J x)=J (J (T x)))
    (rat : ∀ x, S x=x → T x=x → J x=x)
    (torsion : ∀ x, J (x-J x)=x-J x → S x=x)
    {p q : A} (ps : S p=p) (pt : T p=p) (pj : J p=p) (pn : p+p≠0)
    (trans : S q=q+p) : False := by
  have h:=STS q
  rw [trans,map_add,pt,map_add,ps] at h
  have ht : S (T q)=T q-p := eq_sub_of_add_eq h
  let r:=q-T q
  have sr : S r=r+(p+p) := by
    unfold r
    rw [map_sub,trans,ht]
    abel
  have tr : T r= -r := by unfold r; rw [map_sub,TT]; abel
  have a : S (J r-J (J r))=J r-J (J r) := by
    rw [map_sub,SJ,SJ,SJ,sr]
    simp only [map_add,pj]
    abel
  have b : T (J r-J (J r))=J r-J (J r) := by
    rw [map_sub,TJ,TJ,TJ,JJJ,tr]
    simp only [map_neg]
    abel
  have c:=congrArg J (congrArg J (rat _ a b))
  have e : J (r-J r)=r-J r := by
    simpa only [map_sub,JJJ] using c
  rw [torsion r e] at sr
  exact pn (add_left_cancel (sr.symm.trans (add_zero r).symm))

private theorem mod_two (a b : ZMod 2)
    (ab : a≠0 ∨ b≠0) : a^3+3*a^2*b-6*a*b^2+b^3 ≠ 0 := by
  have h : ∀ c d : ZMod 2, c^3+3*c^2*d-6*c*d^2+d^3=0 → c=0 ∧ d=0 := by decide
  intro e
  obtain ⟨ha,hb⟩:=h a b e
  exact ab.elim (fun x => x ha) (fun x => x hb)

private theorem x_ne (l : ℚ) : x l≠0 := by
  intro h
  unfold x at h
  rw [← l.num_div_den] at h
  have h0 : (l.den:ℚ)≠0 := by exact_mod_cast l.den_ne_zero
  field_simp at h
  have e : l.num^3+3*l.num^2*(l.den:ℤ)-6*l.num*(l.den:ℤ)^2+(l.den:ℤ)^3=0 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination h
  have cp : IsCoprime l.num (l.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using l.reduced)
  let g := Int.castRingHom (ZMod 2)
  apply mod_two _ _ (cp.map g).ne_zero_or_ne_zero
  simpa only [map_add,map_sub,map_pow,map_mul,map_zero,map_ofNat] using congrArg g e

theorem rational_fixed {l u : ℚ} (h : l*(l-1)=u^3) : u=0 := by
  by_contra hu
  have zz : z u≠0 := by
    unfold z
    apply mul_ne_zero (mul_ne_zero (by norm_num) hu)
    nlinarith [sq_nonneg (2*l-1)]
  exact ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) _ _ _
      (x_ne l) (x_ne (1-l)) (neg_ne_zero.mpr zz)
      (by linear_combination (boundary h).2))

#print axioms constant_obstruction
#print axioms rational_fixed
end ThreeCubesResearch.ICN.Torus.Lift
