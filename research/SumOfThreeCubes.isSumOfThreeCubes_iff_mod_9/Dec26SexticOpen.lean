import Dec26SexticImage

/-! Precisely which rational triples are obtained by the free sextic
construction with u and the two linear factors of g²-h²/4 nonzero. -/

namespace ThreeCubesResearch.SexticCubic

open SexticPair

def Free (n s z r : ℚ) : Prop :=
  ∃ u a p q k w : ℚ, u≠0 ∧ p*q≠0 ∧ k≠0 ∧ w≠0 ∧
    coeff n u a ((p+q)/2) (p-q)=k ∧ S n u a ((p+q)/2) (p-q)=(k*w)^3 ∧
    s= -k*w^2 ∧ Z n u a ((p+q)/2) (p-q)=k*z ∧
    D n u a ((p+q)/2) (p-q)=k^2*w*r

variable {n s z r u a p q A B d : ℚ}

theorem recover (hu : u≠0) (hp : p*q≠0) (hs : s≠0) (hd : d≠0)
    (hl : L n A B=s*d^2) (hm : M n A B=(s*d)^3)
    (hf : u^3=F n A B p q) (hr : u*a=R n A B p q) :
    (Z n u a ((p+q)/2) (p-q)= -(p*q)^2*s*d^2*z ∧
      D n u a ((p+q)/2) (p-q)= -(p*q)^3*s^2*d^3*r) ↔
    (h n A B s d p q=3*u^2*z ∧ j n A B s d p q=9*u^3*r) := by
  have he := hessian hf hr
  have hj := jacobian hf hr
  obtain ⟨h₁,h₂,_⟩ := normalized hl hm p q
  rw [h₁] at he
  rw [h₂] at hj
  constructor
  · rintro ⟨hz,hD⟩
    rw [hz] at he
    rw [hD] at hj
    constructor
    · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hp)
        (mul_ne_zero hs (pow_ne_zero 2 hd)))
      linear_combination he
    · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hp)
        (mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 3 hd)))
      linear_combination hj
  · rintro ⟨hz,hD⟩
    rw [hz] at he
    rw [hD] at hj
    constructor
    · apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℚ)≠0) (pow_ne_zero 2 hu))
      linear_combination he
    · apply mul_left_cancel₀ (mul_ne_zero (by decide : (9:ℚ)≠0) (pow_ne_zero 3 hu))
      linear_combination hj

theorem free_chart (fr : Free n s z r) : Chart n s z r := by
  obtain ⟨u,a,p,q,k,w,hu,hp,hk,hw,hc,he,hs,hz,hr⟩ := fr
  let A := left n u a p q/(p*q^2)
  let B := right n u a p q/(p^2*q)
  let d := -1/(p*q*w)
  have ns : s≠0 := hs.symm ▸ mul_ne_zero (neg_ne_zero.mpr hk) (pow_ne_zero 2 hw)
  have hd : d≠0 := div_ne_zero (by decide) (mul_ne_zero hp hw)
  have np := left_ne_zero_of_mul hp
  have nq := right_ne_zero_of_mul hp
  obtain ⟨hf,ha⟩ := (coordinates (n:=n) (u:=u) (a:=a) (p:=p) (q:=q) (A:=A) (B:=B)).mp
    ⟨by unfold A; field_simp, by unfold B; field_simp⟩
  obtain ⟨e₁,e₂⟩ := components hf ha
  rw [e₁] at he
  rw [e₂] at hc
  have hl : L n A B=s*d^2 := by
    rw [hs]
    unfold d
    field_simp
    linear_combination -hc
  have hm : M n A B=(s*d)^3 := by
    rw [hs]
    unfold d
    field_simp
    linear_combination he
  refine ⟨A,B,d,p,q,u,ns,hd,hu,hl,hm,hf.symm,?_⟩
  apply (recover hu hp ns hd hl hm hf ha).mp
  rw [hz,hr,hs]
  unfold d
  constructor <;> field_simp

theorem chart_free (hn : ∀ t : ℚ, n≠t^3) (ct : Chart n s z r) : Free n s z r := by
  obtain ⟨A,B,d,p,q,u,hs,hd,hu,hl,hm,hf,hh,hj⟩ := ct
  have np : p≠0 := by
    rintro rfl
    have nq : q≠0 := by
      rintro rfl
      simp [F] at hf
      exact pow_ne_zero 3 hu hf.symm
    apply hn (-u/q)
    unfold F at hf
    field_simp
    linear_combination -hf
  have nq : q≠0 := by
    rintro rfl
    apply hn (-u/p)
    unfold F at hf
    field_simp
    linear_combination -hf
  have hp := mul_ne_zero np nq
  let a := R n A B p q/u
  have ha : u*a=R n A B p q := mul_div_cancel₀ _ hu
  let k := -(p*q)^2*s*d^2
  let w := -1/(p*q*d)
  have hk : k≠0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hp)) hs)
    (pow_ne_zero 2 hd)
  have hw : w≠0 := div_ne_zero (by decide) (mul_ne_zero hp hd)
  obtain ⟨hz,hr⟩ := (recover hu hp hs hd hl hm hf.symm ha).mpr ⟨hh,hj⟩
  obtain ⟨e₁,e₂⟩ := components hf.symm ha
  rw [hm] at e₁
  rw [hl] at e₂
  refine ⟨u,a,p,q,k,w,hu,hp,hk,hw,?_,?_,?_,hz,?_⟩
  · unfold k
    linear_combination e₂
  · rw [e₁]
    unfold k w
    field_simp
  · unfold k w
    field_simp
  · rw [hr]
    unfold k w
    field_simp

theorem free_iff (hn : ∀ t : ℚ, n≠t^3) (hs : s≠0) (hne : 2*s^3+9*n≠0) :
    Free n s z r ↔ 4*z^3-3*s*r^2=s^3+4*n ∧ Aux n s z r :=
  (Iff.intro free_chart (chart_free hn)).trans
    (chart_iff (by simpa using hn 0) hs hne)

#print axioms free_chart
#print axioms chart_free
#print axioms free_iff

end ThreeCubesResearch.SexticCubic
