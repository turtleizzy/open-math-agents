import Dec27IDShiftClash

/-! At a hard level with unit norm no independent pair spans a parabolic section. -/
namespace ThreeCubesResearch.IDShift.Pt
open NormGrid

variable {n m a b : ℤ} {P Q R : Pt}

theorem mixed_remove (ha : a≠0) (h : mixed n P (sm a Q) R=0) : mixed n P Q R=0 := by
  have f := mixed_sm n a 1 P Q R
  rw [show sm 1 R=R by simp [sm],h,mul_one] at f
  exact (mul_eq_zero.mp f.symm).resolve_left ha

theorem mixed_remove' (ha : a≠0) (h : mixed n P Q (sm a R)=0) : mixed n P Q R=0 := by
  have f := mixed_sm n 1 a P Q R
  rw [show sm 1 Q=Q by simp [sm],h,one_mul] at f
  exact (mul_eq_zero.mp f.symm).resolve_left ha

theorem mixed_comb (n : ℤ) (P Q R : Pt) (a b : ℤ) :
    mixed n P Q (comb Q R a b)=2*a*pol n Q P+b*mixed n P Q R := by
  simp only [mixed,comb,pol]
  ring

theorem no_radical (hn : hard n) (hp : cube n P=0) (hu : ¬3∣norm n P)
    (h : plane n Q R) (hi : independent Q R) (ht : pol n Q P=0)
    (he : mixed n P Q R=0) : False := by
  have prof : Profile P.x P.y P.z :=
    profile hn (r:=P.r) (s:=P.s) (t:=P.t) hu (sub_eq_zero.mp hp)
  obtain ⟨c,Q',hc,rfl,hp'⟩ := prim hi.first
  replace h := h.remove hc
  replace hi := hi.remove hc
  rw [pol_sm] at ht
  replace ht := (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 2 hc)
  replace he := mixed_remove hc he
  obtain ⟨m,hm⟩ : 3∣n := by unfold hard at hn;omega
  have hm' : ¬3∣m := by unfold hard at hn;omega
  subst n
  have hr := h.nonunit hn hi
  have ht' := (scaled hm' prof h.first hr ht hp').1
  have hnz : Q'.t≠0 := by intro e;exact ht' (e.symm ▸ dvd_zero 3)
  let S := comb Q' R (-R.t) Q'.t
  have hs : plane (3*m) Q' S := h.change (-R.t) Q'.t
  have hs' : independent Q' S := hi.change _ hnz
  have hs0 : S.t=0 := by simp only [S,comb];ring
  have hs1 : mixed (3*m) P Q' S=0 := by rw [show S=comb Q' R (-R.t) Q'.t from rfl,mixed_comb,ht,he];ring
  obtain ⟨d,T,hd,hT,hpT⟩ := prim hs'.symm.first
  rw [hT] at hs hs' hs0 hs1
  have hT' : T.t=0 := (mul_eq_zero.mp hs0).resolve_left hd
  have hF := hs.symm.remove hd
  exact clash hm' prof h.first hr ht hp' hF.first (hF.nonunit hn (hs'.symm.remove hd))
    hT' hF.polar (mixed_remove' hd hs1) hpT

def determinant (n : ℤ) (P Q R : Pt) :=
  (mixed n P Q R)^2-4*pol n Q P*pol n R P

theorem pol_comb (n : ℤ) (P Q R : Pt) (a b : ℤ) :
    pol n (comb Q R a b) P =
    a^2*pol n Q P+a*b*mixed n P Q R+b^2*pol n R P := by
  simp only [pol,comb,mixed]
  ring

theorem mixed_swap (n : ℤ) (P Q R : Pt) : mixed n P Q R=mixed n P R Q := by
  unfold mixed
  ring

theorem nondegenerate (hn : hard n) (hp : cube n P=0) (hu : ¬3∣norm n P)
    (h : plane n Q R) (hi : independent Q R) : determinant n P Q R≠0 := by
  intro e
  unfold determinant at e
  by_cases ha : pol n Q P=0
  · apply no_radical hn hp hu h hi ha
    by_contra he
    exact pow_ne_zero 2 he (by simpa [ha] using e)
  have hb := mul_ne_zero (by decide : (2:ℤ)≠0) ha
  apply no_radical hn hp hu (h.change (-mixed n P Q R) (2*pol n Q P)).symm
    (hi.change _ hb).symm
  · rw [pol_comb]
    linear_combination -pol n Q P * e
  rw [mixed_swap,mixed_comb]
  ring

#print axioms no_radical
#print axioms nondegenerate
end ThreeCubesResearch.IDShift.Pt
