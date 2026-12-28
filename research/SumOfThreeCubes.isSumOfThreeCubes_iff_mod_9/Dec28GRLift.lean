import Mathlib

/-!
Global lifting of exact Pell points through all powers of a prescribed modulus.
The recurrence constructs a new integer point at every step.
-/

namespace ThreeCubesResearch.GRLift

variable {m B u b g e C : ℤ}

def scale (m B : ℤ) := 81*(3*m)^2*B^2

structure Unit (m B u b : ℤ) : Prop where
  hu : 1<u
  hb : 0<b
  pell : u^2-85*scale m B*b^2=1
  level : scale m B∣u-1
  cop : IsCoprime (3*m) b

structure Mark (m B g e : ℤ) : Prop where
  hg : 1<g
  he : 0<e
  pell : 85*m^2*g^2-81*e^2=4
  level : 243*B∣g-1
  cop : IsCoprime (3*m) e

private theorem powers (hc : 0<C) (hu : 1<u) (hb : 0<b) (he : u^2-85*C*b^2=1)
    (hl : C∣u-1) (j : ℕ) :
    ∃ U V : ℤ, 0<U ∧ 0≤V ∧ (0<j → 0<V) ∧ U^2-85*C*V^2=1 ∧
      C∣U-1 ∧ C∣V-j*b := by
  induction j with
  | zero => exact ⟨1,0,by norm_num⟩
  | succ j ih =>
    obtain ⟨U,V,hU,hV,_,hP,hL,hJ⟩ := ih
    have hu' : 0<u := by omega
    refine ⟨u*U+85*C*b*V,u*V+b*U,by positivity,by positivity,fun _ => by positivity,?_,?_,?_⟩
    · linear_combination (U^2-85*C*V^2)*he+hP
    · rw [show u*U+85*C*b*V-1=(u-1)*U+(U-1)+C*(85*b*V) by ring]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left hl _) hL) (dvd_mul_right _ _)
    · rw [Nat.cast_succ,show u*V+b*U-(↑j+1)*b=(u-1)*V+b*(U-1)+(V-j*b) by ring]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left hl _) (dvd_mul_of_dvd_right hL _)) hJ

theorem Unit.next (hm : 0 < m) (h₂ : ¬2∣m) (hB : 0<B) (p : Unit m B u b) :
    ∃ U b' : ℤ, Unit m (3*m*B) U b' := by
  have hp : 0<3*m := by omega
  have hs : 0<scale m B := by unfold scale;positivity
  obtain ⟨U,V,hU,_,hV,hP,hL,hJ⟩ := powers hs p.hu p.hb p.pell p.level (3*m).toNat
  have hV' := hV (by omega)
  rw [Int.toNat_of_nonneg hp.le] at hJ
  obtain ⟨i,hi⟩ := hJ
  let b' := b+3*m*(81*B^2*i)
  have hbb : V=3*m*b' := by unfold b';unfold scale at hi;linear_combination hi
  have hb' : 0<b' := pos_of_mul_pos_right (by rw [←hbb];exact hV') hp.le
  have hU' : 1<U := by
    have h := mul_pos (mul_pos (by decide : (0:ℤ)<85) hs) (sq_pos_of_pos hV')
    nlinarith only [hU,h,hP]
  have hP' : U^2-85*scale m (3*m*B)*b'^2=1 := by
    rw [hbb] at hP
    unfold scale at hP ⊢
    linear_combination hP
  have hco : IsCoprime (3*m) (U+1) := by
    have h₂' : IsCoprime (3*m) 2 := (Int.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    obtain ⟨i,hi⟩ := hL
    unfold scale at hi
    rw [show U+1=2+(3*m)*(81*(3*m)*B^2*i) by linear_combination hi]
    exact h₂'.add_mul_left_right _
  refine ⟨U,b',hU',hb',hP',?_,p.cop.add_mul_left_right _⟩
  obtain ⟨i,hi⟩ := hL
  have hd : (3*m)^2∣i*(U+1) := by
    refine ⟨85*b'^2,?_⟩
    apply mul_left_cancel₀ hs.ne'
    unfold scale at hi hP' ⊢
    linear_combination hP'-(U+1)*hi
  obtain ⟨j,hj⟩ := (hco.pow_left (m:=2)).dvd_of_dvd_mul_right hd
  exact ⟨j,by unfold scale at hi ⊢;linear_combination hi+81*(3*m)^2*B^2*hj⟩

private theorem hit {N c w : ℤ} (hn : 0<N) (h : IsCoprime N w) :
    ∃ j : ℕ, 0<j ∧ N∣c+j*w := by
  obtain ⟨a,b,hb⟩ := h
  let x := (-c*b)%N+N
  have hx : 0<x := by have := Int.emod_nonneg (-c*b) hn.ne';unfold x;omega
  refine ⟨x.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg hx.le]
  refine ⟨c*a+(1-(-c*b)/N)*w,?_⟩
  unfold x
  have e := Int.emod_add_mul_ediv (-c*b) N
  linear_combination -c*hb+w*e

theorem Mark.next (hm : 0 < m) (hB : 0<B) (p : Unit m B u b) (q : Mark m B g e) :
    ∃ G E : ℤ, g<G ∧ Mark m (3*m*B) G E := by
  have hn : 0<3*m := by omega
  have hs : 0<scale m B := by unfold scale;positivity
  obtain ⟨c,hc⟩ := q.level
  obtain ⟨j,hj,i,hi⟩ := hit (c:=c) hn (p.cop.mul_right q.cop)
  obtain ⟨U,V,hU,_,hV,hP,⟨r,hr⟩,⟨s,hs'⟩⟩ := powers hs p.hu p.hb p.pell p.level j
  have hV' := hV hj
  have hg := q.hg
  have he := q.he
  have inc : g<U*g+243*B*V*e := lt_add_of_le_of_pos
    (le_mul_of_one_le_left (by omega) hU) (by positivity)
  refine ⟨U*g+243*B*V*e,U*e+255*m^2*B*V*g,inc,by omega,by positivity,?_,?_,?_⟩
  · unfold scale at hP
    linear_combination (85*m^2*g^2-81*e^2)*hP+q.pell
  · refine ⟨i+m*B*r*g+81*(3*m)*B^2*s*e,?_⟩
    unfold scale at hr hs'
    linear_combination hc+243*B*hi+g*hr+243*B*e*hs'
  · rw [show U*e+255*m^2*B*V*g=e+(3*m)*(81*(3*m)*B^2*r*e+85*m*B*V*g) by
      unfold scale at hr;linear_combination e*hr]
    exact q.cop.add_mul_left_right _

theorem lift (hm : 0 < m) (h₂ : ¬2∣m) (p : Unit m 1 u b) (q : Mark m 1 g e)
    (k : ℕ) :
    ∃ U V G E : ℤ, Unit m ((3*m)^k) U V ∧ Mark m ((3*m)^k) G E ∧ k<G := by
  induction k with
  | zero => exact ⟨u,b,g,e,by rw [pow_zero];have := q.hg;exact ⟨p,q,by omega⟩⟩
  | succ k ih =>
    obtain ⟨u,b,g,e,p,q,hg⟩ := ih
    obtain ⟨U,V,hU⟩ := p.next hm h₂ (by positivity)
    obtain ⟨G,E,hG,hE⟩ := q.next hm (by positivity) p
    rw [pow_succ']
    exact ⟨U,V,G,E,hU,hE,by omega⟩

#print axioms Unit.next
#print axioms Mark.next
#print axioms lift

end ThreeCubesResearch.GRLift
