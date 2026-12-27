import Dec27IDShiftLine

/-! The polar form of the auxiliary norm cubic and integral plane changes. -/
namespace ThreeCubesResearch.IDShift
open NormGrid

@[ext] structure Pt where
  r : ℤ
  s : ℤ
  t : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

namespace Pt

def norm (n : ℤ) (P : Pt) : ℤ := N n ⟨P.r,P.s,P.t⟩
def cube (n : ℤ) (P : Pt) : ℤ := P.x^3+P.y^3+P.z^3-n*P.norm n
def pol (n : ℤ) (Q P : Pt) : ℤ :=
  P.x*Q.x^2+P.y*Q.y^2+P.z*Q.z^2 -
    n*(P.r*(Q.r^2-n*Q.s*Q.t)+n*(P.s*(Q.s^2-Q.r*Q.t)+P.t*(n*Q.t^2-Q.r*Q.s)))

def mixed (n : ℤ) (P Q R : Pt) : ℤ :=
  2*(P.x*Q.x*R.x+P.y*Q.y*R.y+P.z*Q.z*R.z) -
  n*(P.r*(2*Q.r*R.r-n*(Q.s*R.t+Q.t*R.s))+
     n*(P.s*(2*Q.s*R.s-Q.r*R.t-Q.t*R.r)+P.t*(2*n*Q.t*R.t-Q.r*R.s-Q.s*R.r)))

def sm (a : ℤ) (P : Pt) : Pt := ⟨a*P.r,a*P.s,a*P.t,a*P.x,a*P.y,a*P.z⟩
def comb (Q R : Pt) (a b : ℤ) : Pt :=
  ⟨a*Q.r+b*R.r,a*Q.s+b*R.s,a*Q.t+b*R.t,a*Q.x+b*R.x,a*Q.y+b*R.y,a*Q.z+b*R.z⟩

def plane (n : ℤ) (Q R : Pt) := ∀ a b, cube n (comb Q R a b)=0
def independent (Q R : Pt) := ∀ a b, sm a Q=sm b R → a=0 ∧ b=0
def primitive (Q : Pt) := ¬(3∣Q.r ∧ 3∣Q.s ∧ 3∣Q.t ∧ 3∣Q.x ∧ 3∣Q.y ∧ 3∣Q.z)
def ht (Q : Pt) := Q.r.natAbs+Q.s.natAbs+Q.t.natAbs+Q.x.natAbs+Q.y.natAbs+Q.z.natAbs

variable {n a b : ℤ} {P Q R : Pt}

theorem cube_sm (n a : ℤ) (P : Pt) : cube n (sm a P)=a^3*cube n P := by
  simp only [sm,cube,norm,N]
  ring

theorem pol_sm (n a : ℤ) (Q P : Pt) : pol n (sm a Q) P=a^2*pol n Q P := by
  simp only [pol,sm]
  ring

theorem mixed_sm (n a b : ℤ) (P Q R : Pt) :
    mixed n P (sm a Q) (sm b R)=a*b*mixed n P Q R := by
  simp only [mixed,sm]
  ring

theorem sm_sm (a b : ℤ) (P : Pt) : sm a (sm b P)=sm (a*b) P := by
  ext <;> simp only [sm,mul_assoc]

theorem prim {Q : Pt} (h : ht Q≠0) :
    ∃ (a : ℤ) (P : Pt), a≠0 ∧ Q=sm a P ∧ primitive P := by
  induction k : ht Q using Nat.strong_induction_on generalizing Q with
  | h k ih =>
  by_cases hp : primitive Q
  · exact ⟨1,Q,one_ne_zero,by simp [sm],hp⟩
  unfold primitive at hp
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht'⟩,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := not_not.mp hp
  let B : Pt := ⟨r,s,t,x,y,z⟩
  have e : Q=sm 3 B := Pt.ext hr hs ht' hx hy hz
  have he : ht Q=3*ht B := by
    rw [e]
    simp only [ht,sm,Int.natAbs_mul]
    norm_num
    ring
  obtain ⟨a,P,ha,hb,hp⟩ := ih (ht B) (by omega) (Q:=B) (by omega) rfl
  exact ⟨3*a,P,mul_ne_zero (by decide) ha,by rw [e,hb,sm_sm],hp⟩

theorem plane.symm (h : plane n Q R) : plane n R Q := by
  intro a b
  rw [show comb R Q a b=comb Q R b a by ext <;> simp only [comb,add_comm]]
  exact h b a

theorem plane.first (h : plane n Q R) : cube n Q=0 := by
  simpa [comb] using h 1 0

theorem plane.polar (h : plane n Q R) : pol n Q R=0 := by
  have hi := h 1 1
  have hj := h 1 (-1)
  have hk := h.symm.first
  simp only [cube,norm,N,comb] at hi hj hk
  unfold pol
  apply mul_left_cancel₀ (by decide : (6:ℤ)≠0)
  linear_combination hi-hj-2*hk

theorem plane.remove (h : plane n (sm a Q) R) (ha : a≠0) : plane n Q R := by
  intro i j
  apply mul_left_cancel₀ (pow_ne_zero 3 ha)
  rw [mul_zero,←cube_sm,show sm a (comb Q R i j)=comb (sm a Q) R i (a*j) by
    ext <;> simp only [sm,comb] <;> ring]
  exact h i _

theorem plane.change (h : plane n Q R) (a b : ℤ) : plane n Q (comb Q R a b) := by
  intro i j
  rw [show comb Q (comb Q R a b) i j=comb Q R (i+a*j) (b*j) by
    ext <;> simp only [comb] <;> ring]
  exact h _ _

theorem independent.symm (h : independent Q R) : independent R Q := by
  intro a b e
  exact (h _ _ e.symm).symm

theorem independent.first (h : independent Q R) : ht Q≠0 := by
  intro e
  simp only [ht,Nat.add_eq_zero_iff,Int.natAbs_eq_zero] at e
  obtain ⟨⟨⟨⟨⟨hr,hs⟩,ht⟩,hx⟩,hy⟩,hz⟩ := e
  exact one_ne_zero (h 1 0 (by simp [sm,hr,hs,ht,hx,hy,hz])).1

theorem independent.remove (h : independent (sm a Q) R) (ha : a≠0) : independent Q R := by
  intro i j e
  have f : sm i (sm a Q)=sm (a*j) R := by
    rw [sm_sm,mul_comm i a,←sm_sm,e,sm_sm]
  exact ⟨(h _ _ f).1,(mul_eq_zero.mp (h _ _ f).2).resolve_left ha⟩

theorem independent.change (h : independent Q R) (a : ℤ) (hb : b≠0) :
    independent Q (comb Q R a b) := by
  intro i j e
  have f : sm (i-a*j) Q=sm (b*j) R := by
    rw [Pt.ext_iff] at e
    simp only [sm,comb] at e
    obtain ⟨e1,e2,e3,e4,e5,e6⟩ := e
    ext <;> simp only [sm]
    · linear_combination e1
    · linear_combination e2
    · linear_combination e3
    · linear_combination e4
    · linear_combination e5
    · linear_combination e6
  obtain ⟨hl,hr⟩ := h _ _ f
  have hj := (mul_eq_zero.mp hr).resolve_left hb
  exact ⟨by simpa [hj] using hl,hj⟩

theorem plane.nonunit (h : plane n Q R) (hn : hard n) (hi : independent Q R) :
    3∣Q.r := by
  by_contra hr
  have hm : ¬3∣N n ⟨Q.r,Q.s,Q.t⟩ := by
    intro hd
    have h3 : 3∣n := by unfold hard at hn;omega
    apply hr
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    rw [show Q.r^3=N n ⟨Q.r,Q.s,Q.t⟩-n*(Q.s^3+n*Q.t^3-3*Q.r*Q.s*Q.t) by
      simp only [N];ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left h3 _)
  have hl : Line n Q.r Q.s Q.t Q.x Q.y Q.z R.r R.s R.t R.x R.y R.z := by
    intro i j
    exact sub_eq_zero.mp (h i j)
  obtain ⟨hr0,h1,h2,h3,h4,h5⟩ := hl.trivial hn hm
  exact hr0 (hi R.r Q.r (Pt.ext (mul_comm _ _) h1.symm h2.symm h3.symm h4.symm h5.symm)).2

#print axioms plane.nonunit
#print axioms prim
end Pt
end ThreeCubesResearch.IDShift
