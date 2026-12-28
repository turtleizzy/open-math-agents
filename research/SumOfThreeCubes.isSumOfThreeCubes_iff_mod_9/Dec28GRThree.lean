import Dec28GRRay

/-!
All rescalings of a direction for the transfer from 3 to 81.
There is no bound on the entries in either triple.
-/

namespace ThreeCubesResearch.GRThree

variable {x z y X Z Y a b c d e p : ℤ}

private lemma castEq {x y : ℤ} (k : ℕ) (h : x=y) :
    (x:ZMod k)=y := by rw [h]

theorem three (t : 4*y^3-a^3-3*a*e^2=12) :
    a ≡ 1 [ZMOD 3] ∧ 3∣e := by
  have test : ∀ A B E : ZMod 9, 4*B^3-A^3-3*A*E^2=12 → 3*A=3 ∧ 3*E=0 :=
    by decide +kernel
  have h := castEq 9 t
  push_cast at h
  obtain ⟨u,v⟩ := test a y e h
  have ha : (9:ℤ)∣3*a-3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    (by push_cast;exact sub_eq_zero.mpr u)
  have he : (9:ℤ)∣3*e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    (by push_cast;exact v)
  rw [Int.modEq_iff_dvd]
  omega

theorem seven (t : 4*y^3-a^3-3*a*e^2=12)
    (h : p*(p^2*(4*y^3-a^3)-3*a*d^2)=324) (hp : p ≡ 1 [ZMOD 7]) : False := by
  have test : ∀ A B D E : ZMod 7, 4*B^3-A^3-3*A*E^2=12 →
      4*B^3-A^3-3*A*D^2≠324 := by decide +kernel
  have t₀ := castEq 7 t
  have h₀ := castEq 7 h
  have h₁ := (ZMod.intCast_eq_intCast_iff p 1 7).mpr hp
  push_cast at t₀ h₀ h₁
  rw [h₁,one_pow,one_mul,one_mul] at h₀
  exact test a y d e t₀ h₀

theorem twentyseven (ha : a ≡ 1 [ZMOD 3]) (he : 3∣e)
    (h : p*(p^2*(4+a*e^2)-a*d^2)=108)
    (hp : p= -3 ∨ p=9 ∨ p= -9 ∨ p=27) : False := by
  have test : ∀ A D : ZMod 27, let r := (1+3*A)*D^2
              r≠18 ∧ r≠15 ∧ r≠12 ∧ r≠23 := by decide +kernel
  obtain ⟨A,hA⟩ : ∃ A : ℤ, a=1+3*A := by
    rw [Int.modEq_iff_dvd] at ha
    obtain ⟨A,hA⟩ := ha
    exact ⟨-A,by omega⟩
  obtain ⟨E,rfl⟩ := he
  have hr : 27∣a*d^2-18 ∨ 27∣a*d^2-15 ∨ 27∣a*d^2-12 ∨ 27∣a*d^2-23 := by
    rcases hp with h₁|h₁|h₁|h₁ <;> subst p <;> ring_nf at h <;> omega
  obtain ⟨i,j,k,l⟩ := test A d
  rw [hA] at hr
  rcases hr with r|r|r|r <;>
    have u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mpr r <;>
    push_cast at u <;> first | exact i (sub_eq_zero.mp u) | exact j (sub_eq_zero.mp u) |
      exact k (sub_eq_zero.mp u) | exact l (sub_eq_zero.mp u)

private lemma divisors28 {v : ℤ} (h : v∣28) : -28≤v ∧ v≤28 := by
  have t := Int.le_of_dvd (by decide : (0:ℤ)<28) h
  have s := Int.le_of_dvd (by decide : (0:ℤ)<28) (neg_dvd.mpr h)
  omega

private def exceptional (y : ℤ) : Prop :=
  y=550 ∨ y=136 ∨ y=10 ∨ y=5491 ∨ y=127

private instance (v : ℤ) : Decidable (exceptional v) := by unfold exceptional;infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem table28 : ∀ i j : Fin 57,
    let a := (i.val:ℤ)-28
    let b := (j.val:ℤ)-28
    let c := 28/(a*b)
    a*b∣28 → a%3=1 → 2∣c-b-a → exceptional ((a^3+3*a*(c-b)^2+12)/4) :=
  by decide +kernel

private theorem no_cube (h : exceptional (y^3)) : False := by
  have test : ∀ t : ZMod 313, t^3≠550 ∧ t^3≠136 ∧ t^3≠10 ∧ t^3≠5491 ∧ t^3≠127 :=
    by decide +kernel
  obtain ⟨i,j,k,l,m⟩ := test y
  rcases h with h|h|h|h|h <;> have u := castEq 313 h <;> push_cast at u <;>
    first | exact i u | exact j u | exact k u | exact l u | exact m u

theorem opposite (t : 4*y^3-a^3-3*a*e^2=12) (ht : 2∣e-a)
    (h : a*(d^2-e^2)=112) (hd : 2∣d-e) (he : 2∣d+e) : False := by
  obtain ⟨b,hb⟩ := hd
  obtain ⟨c,hc⟩ := he
  have hf : a*b*c=28 := by
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination h-a*(d+e)*hb-2*a*b*hc
  have h₁ := divisors28 (v:=a) ⟨b*c,by linear_combination -hf⟩
  have h₂ := divisors28 (v:=b) ⟨a*c,by linear_combination -hf⟩
  have h₃ : a*b≠0 := by intro e;rw [e,zero_mul] at hf;omega
  have h₄ : 28/(a*b)=c := by rw [←hf,Int.mul_ediv_cancel_left _ h₃]
  have h₅ := (three t).1
  let i : Fin 57 := ⟨(a+28).toNat,by omega⟩
  let j : Fin 57 := ⟨(b+28).toNat,by omega⟩
  have v := table28 i j
  dsimp only at v
  rw [show (i.val:ℤ)-28=a by unfold i;simp;omega,
      show (j.val:ℤ)-28=b by unfold j;simp;omega,
      h₄,show c-b=e by omega] at v
  apply no_cube (y:=y)
  rw [show y^3=(a^3+3*a*e^2+12)/4 by omega]
  exact v ⟨c,hf.symm⟩ h₅ ht

private theorem divisors27 (h : p∣27) :
    p=1 ∨ p= -1 ∨ p=3 ∨ p= -3 ∨ p=9 ∨ p= -9 ∨ p=27 ∨ p= -27 := by
  have test : ∀ i : Fin 55, let j := (i.val:ℤ)-27
              j∣27 → j=1 ∨ j= -1 ∨ j=3 ∨ j= -3 ∨ j=9 ∨ j= -9 ∨ j=27 ∨ j= -27 :=
    by decide +kernel
  have t := Int.le_of_dvd (by decide : (0:ℤ)<27) h
  have s := Int.le_of_dvd (by decide : (0:ℤ)<27) (neg_dvd.mpr h)
  let i : Fin 55 := ⟨(p+27).toNat,by omega⟩
  have u := test i
  dsimp only at u
  rw [show (i.val:ℤ)-27=p by unfold i;simp;omega] at u
  exact u h

theorem rigid (hX : X^3+Z^3+Y^3=81) (hx : x^3+z^3+y^3=3)
    (hs : (X+Z)*y=(x+z)*Y) :
    ((X=3*x ∧ Z=3*z) ∨ (X=3*z ∧ Z=3*x)) ∧ Y=3*y := by
  let a := -(x+z)
  let e := x-z
  let d := X-Z
  have t : 4*y^3-a^3-3*a*e^2=12 := by unfold a e;linear_combination 4*hx
  obtain ⟨ha,he⟩ := three t
  have hna : ¬3∣a := by rw [Int.modEq_iff_dvd] at ha;omega
  have ha₀ : a≠0 := by intro f;apply hna;rw [f];exact dvd_zero _
  have h₃ := (Int.prime_three.coprime_iff_not_dvd.mpr hna).symm
  have hy : IsCoprime a y := by
    have hy₃ : IsCoprime a (y^3) := by
      rw [show y^3=3+a*(x^2-x*z+z^2) by unfold a;linear_combination hx]
      exact h₃.add_mul_left_right _
    exact hy₃.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 3≠0))
  obtain ⟨p,hp⟩ : a∣-(X+Z) :=
    hy.dvd_of_dvd_mul_right ⟨Y,by unfold a;linear_combination -hs⟩
  have hA : X+Z= -p*a := by linear_combination -hp
  have hY : Y=p*y := by
    apply mul_left_cancel₀ ha₀
    unfold a at hA ⊢
    linear_combination hs-y*hA
  rw [hY] at hX
  have h₈₁ : p∣81 := ⟨p^2*y^3-a*(X^2-X*Z+Z^2),by
    linear_combination -hX+(X^2-X*Z+Z^2)*hA⟩
  have H : p*(p^2*(4*y^3-a^3)-3*a*d^2)=324 := by
    unfold d
    linear_combination 4*hX-((X+Z)^2-(X+Z)*p*a+(p*a)^2+3*(X-Z)^2)*hA
  have H' : p*(p^2*(4+a*e^2)-a*d^2)=108 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination H-p^3*t
  have h₂₇ : p∣27 := by
    have h₁₀₈ : p∣108 := ⟨_,H'.symm⟩
    exact dvd_sub h₁₀₈ h₈₁
  have hp₃ : p=3 := by
    rcases divisors27 h₂₇ with h|h|h|h|h|h|h|h
    · exact (seven t H (by rw [h])).elim
    · subst p
      have hde : a*(d^2-e^2)=112 := by
        apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
        linear_combination H+t
      refine (opposite t ?_ hde ?_ ?_).elim <;> unfold e a d at * <;> omega
    · exact h
    · exact (twentyseven ha he H' (by tauto)).elim
    · exact (twentyseven ha he H' (by tauto)).elim
    · exact (twentyseven ha he H' (by tauto)).elim
    · exact (twentyseven ha he H' (by tauto)).elim
    · exact (seven t H (by rw [h];decide)).elim
  subst p
  refine ⟨GRRay.aligned (n:=3) ?_ hx ?_ hY ?_,hY⟩
  · rw [hY]
    exact hX
  · unfold a at hA
    omega
  · unfold a at ha₀
    omega

#print axioms rigid
#print axioms three
#print axioms seven
#print axioms twentyseven
#print axioms opposite

end ThreeCubesResearch.GRThree
