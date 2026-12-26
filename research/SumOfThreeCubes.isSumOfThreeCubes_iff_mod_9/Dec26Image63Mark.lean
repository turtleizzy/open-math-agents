import Dec26Image63Minimum

/-! A common description of the two local types of a prime Fermat pair.
Use the primitive Eisenstein factor obtained after removing the factor at three.
It is a Jacobi generator (up to conjugation) times a literal cube. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm CubicJacobi
open EisensteinResidual QuadraticAlgebra

def delta : Eis := 1+2*root

def Mark (p t : ℤ) (C : Eis) : Prop :=
  IsCoprime C (star C) ∧ IsCoprime C.re C.im ∧ ¬3∣C.norm ∧ 3∣C.im ∧
  ∃ u w : ℤ, C.norm=p*w^3 ∧
  ((t=u*w ∧ 2*C.re-C.im= -u^3) ∨ (t=3*(u*w) ∧ C.im=3*u^3))

private theorem two_factors {p N L t : ℤ} (hp : Prime p) (h : ¬IsCoprime p N)
    (cl : IsCoprime N L) (e : N*L=p*t^3) :
    ∃ u w : ℤ, L=u^3 ∧ N=p*w^3 ∧ t=u*w := by
  have dv : p∣N := by_contradiction fun d => h (hp.coprime_iff_not_dvd.mpr d)
  obtain ⟨u,v,w,hL,hv,hn,ht⟩ :=
    three_factors hp.ne_zero isCoprime_one_right cl.symm isCoprime_one_left dv
      (show L*1*N=p*t^3 by rw [mul_one,mul_comm L,e])
  have v1 : v=1 := (show Odd 3 by decide).pow_injective (by change v^3=(1:ℤ)^3;rw [←hv,one_pow])
  exact ⟨u,w,hL,hn,by rw [ht,v1,mul_one]⟩

theorem mark_exists {p a b t : ℤ} (hp : Prime p) (big : 2<p) (hd : TwoClass p)
    (ht : Least p t) (he : a^3+b^3=p*t^3) : ∃ C : Eis, Mark p t C := by
  have hab := least_primitive hp ht he
  have hk : ¬3∣p := by unfold TwoClass at hd;omega
  by_cases hs : 3∣a+b
  · obtain ⟨s,d,v,hd,_,hv,cs,hn,cp,eq⟩ := over_three hk hab he hs
    have div := over_three_norm hp.ne_zero (concentrates_prime hp) ht hd hv cs hn cp eq
    obtain ⟨u,w,hu,hw,he⟩ := two_factors hp div cp eq
    let C : Eis := ⟨a-s,s⟩
    have e : C.norm = Q (a-s) s := norm_formula C
    refine ⟨C,conjugates_coprime cs (Int.prime_three.coprime_iff_not_dvd.mpr hn),cs,
      by rw [e];exact hn,⟨v,hv⟩,u,w,e.trans hw,Or.inr ⟨by rw [hd,he],?_⟩⟩
    exact hv.trans (by rw [hu])
  · have div := normal_norm big hd (concentrates_prime hp) hab ht he hs
    have hn : ¬3∣Q a b := by
      intro h
      apply hs
      apply Int.prime_three.dvd_of_dvd_pow (n:=2)
      rw [show (a+b)^2=Q a b+3*(a*b) by unfold Q;ring]
      exact dvd_add h (dvd_mul_right _ _)
    have hc : IsCoprime (-b) (a-b) := by
      obtain ⟨i,j,h⟩ := hab
      exact ⟨-i-j,i,by linear_combination h⟩
    have cc := (sum_coprime hab hs).symm
    obtain ⟨u,w,hu,hw,et⟩ := two_factors hp div cc
      (show Q a b*(a+b)=p*t^3 by unfold Q;linear_combination he)
    let C : Eis := ⟨-b,a-b⟩
    have eq : C.norm = Q a b := by rw [norm_formula];dsimp [C,Q];ring
    have hz : ¬3∣C.norm := by rw [eq];exact hn
    refine ⟨C,conjugates_coprime hc (Int.prime_three.coprime_iff_not_dvd.mpr ?_),hc,hz,
      normal_mod hd hs he,u,w,eq.trans hw,Or.inl ⟨et,?_⟩⟩
    · exact (show ¬3∣Q (-b) (a-b) by rw [←show C.norm=Q (-b) (a-b) from norm_formula C];exact hz)
    · dsimp [C]
      linear_combination -hu

theorem pure_cube {C : Eis} (co : IsCoprime C (star C)) (hn : ¬3∣C.norm)
    (hi : 3∣C.im) {w : ℤ} (hw : C.norm=w^3) : ∃ B : Eis, C=B^3 := by
  have prod : C*star C=(w:Eis)^3 := by
    rw [←algebraMap_norm_eq_mul_star,hw];simp
  obtain ⟨d,e,he⟩ := exists_associated_pow_of_mul_eq_pow' co prod
  have h3 : (3:ℤ)∣(d^3).im := dvd_trans (by decide : (3:ℤ)∣6) (im_cube d)
  have hn' : ¬(3:ℤ)∣(d^3).norm := by
    intro hh
    apply hn
    rw [←he,map_mul]
    exact dvd_mul_of_dvd_left hh _
  have hu := im_cancel (B:=(e:Eis)) h3 (he.symm ▸ hi) hn'
  have he' : (e:Eis)=1 ∨ (e:Eis)= -1 := by
    have h := unit_cases e
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at h
    rcases h with h|h|h|h|h|h
    · exact Or.inl (by ext <;> simp [h.1,h.2])
    · exact Or.inr (by ext <;> simp [h.1,h.2])
    all_goals rw [h.2] at hu;norm_num at hu
  rcases he' with h|h
  · exact ⟨d,by rw [←he,h,mul_one]⟩
  · exact ⟨-d,by rw [←he,h];ring⟩

theorem mark_factor {p t : ℤ} {C A : Eis} (hp : Prime p) (h : Mark p t C)
    (ha : A.norm=p) (hi : 3∣A.im) :
    ∃ B : Eis, C=A*B^3 ∨ C=star A*B^3 := by
  obtain ⟨co,_,hn,hc,u,w,hw,_⟩ := h
  have aux : ∀ D B : Eis, D.norm=p → 3∣D.im → C=D*B → ∃ W : Eis, B=W^3 := by
    intro D B nd id e
    have cb : IsCoprime B (star B) := by
      apply (co.of_isCoprime_of_dvd_left
        (show B∣C by rw [e];exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
      rw [e,star_mul]
      exact dvd_mul_right _ _
    rw [e,map_mul] at hn hw
    have nb : ¬3∣B.norm := fun h => hn (dvd_mul_of_dvd_right h _)
    have im : 3∣B.im := im_cancel id (by rw [←e];exact hc) (fun h => hn (dvd_mul_of_dvd_left h _))
    apply pure_cube cb nb im (w:=w)
    rw [nd] at hw
    exact mul_left_cancel₀ hp.ne_zero hw
  obtain ⟨B,h|h⟩ := factor_primary hp A C ha ⟨w^3,hw⟩
  · obtain ⟨W,hW⟩ := aux A B ha hi h
    exact ⟨W,Or.inl (by rw [h,hW])⟩
  · obtain ⟨W,hW⟩ := aux (star A) B (by simpa using ha) (by simpa using hi) h
    exact ⟨W,Or.inr (by rw [h,hW])⟩

end ThreeCubesResearch.PrimeImage
