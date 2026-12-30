import Mathlib

/-! A primitive integral point of the split toric cubic at every signed level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

structure Row (n a b c d : ℤ) : Prop where
  level : a+b+c=n
  cube : a*b*c=d^3

def Primitive (a b c : ℤ) : Prop := ∃ i j k : ℤ, i*a+j*b+k*c=1

variable {n a b c d : ℤ}

theorem primitive (h : IsCoprime b c) : Primitive a b c := by
  obtain ⟨j,k,h⟩ := h
  exact ⟨0,j,k,by simpa using h⟩

theorem Row.neg (h : Row n a b c d) : Row (-n) (-a) (-b) (-c) (-d) :=
  ⟨by linear_combination -h.level,by linear_combination -h.cube⟩

def rich (n : ℤ) : Prop :=
  ∃ a b c d, Row n a b c d ∧ IsCoprime b c ∧ (n≠0 → d≠0 ∧ b*d<0)

theorem rich.neg (h : rich n) : rich (-n) := by
  obtain ⟨a,b,c,d,r,bc,nz⟩ := h
  exact ⟨-a,-b,-c,-d,r.neg,bc.neg_left.neg_right,
    fun he => ⟨neg_ne_zero.mpr (nz (neg_ne_zero.mp he)).1,
      by rw [neg_mul_neg];exact (nz (neg_ne_zero.mp he)).2⟩⟩

def h (w : ℤ) := 1-w
def q (w : ℤ) := 1+4*w-8*w^2

theorem seed (w : ℤ) :
    Row (3*w) (h w*q w^2) (-q w) (64*w^3*h w^2) (-4*w*q w*h w) := by
  constructor <;> unfold h q <;> ring

theorem raw {w : ℤ} (hw : w%3≠1) : rich (3*w) := by
  have he : h w≠0 := by unfold h; omega
  have h3 : IsCoprime 3 (h w) := by
    rcases show h w%3=1 ∨ h w%3=2 by unfold h; omega with a|a
    · exact ⟨-(h w/3),1,by omega⟩
    · exact ⟨h w/3+1,-1,by omega⟩
  have qh : IsCoprime (q w) (h w) := by
    rw [show q w= -3+4*(1+2*w)*h w by unfold q h;ring]
    exact h3.neg_left.add_mul_right_left _
  have q2 : IsCoprime (q w) 2 := ⟨1,-2*w+4*w^2,by unfold q;ring⟩
  have qw : IsCoprime (q w) w := ⟨1,-4+8*w,by unfold q;ring⟩
  have qn : q w≠0 := by unfold q;omega
  refine ⟨_,_,_,_,seed w,?_,?_⟩
  · rw [show (64:ℤ)=2^6 by decide]
    exact ((q2.pow_right.mul_right qw.pow_right).mul_right qh.pow_right).neg_left
  intro hn
  have wn : w≠0 := by omega
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) wn) qn) he,?_⟩
  have g : w*h w<0 := by
    unfold h at he ⊢
    rcases show w<0 ∨ 1<w by omega with i|i
    · exact mul_neg_of_neg_of_pos i (by omega)
    exact mul_neg_of_pos_of_neg (by omega) (by omega)
  rw [show -q w * (-4*w*q w*h w)=(w*h w)*(4*q w^2) by ring]
  exact mul_neg_of_neg_of_pos g (by positivity)

def k (u : ℤ) := -1+12*u-24*u^2

theorem reduced (u : ℤ) :
    Row (1-3*u) (9*k u^2*u) (-k u) (192*(1-3*u)^3*u^2) (-12*(1-3*u)*k u*u) := by
  constructor <;> unfold k <;> ring

theorem trimmed (u : ℤ) : rich (1-3*u) := by
  by_cases hu : u=0
  · subst u
    norm_num
    exact ⟨1,1,-1,-1,⟨by norm_num,by norm_num⟩,⟨1,0,by norm_num⟩,by norm_num⟩
  have kh : IsCoprime (k u) u := ⟨-1,12-24*u,by unfold k;ring⟩
  have kw : IsCoprime (k u) (1-3*u) :=
    ⟨3,-4+8*(1-3*u),by unfold k;ring⟩
  have k6 : IsCoprime (k u) 6 := ⟨-1,2*u-4*u^2,by unfold k;ring⟩
  have kn : k u≠0 := by unfold k; omega
  refine ⟨_,_,_,_,reduced u,?_,?_⟩
  · have ks := k6.pow_right (n:=6)
    have sm : IsCoprime (k u) 192 :=
      ks.of_isCoprime_of_dvd_right (by decide)
    exact ((sm.mul_right kw.pow_right).mul_right kh.pow_right).neg_left
  intro hn
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) kn) hu,?_⟩
  have g : (1-3*u)*u<0 := by
    rcases lt_or_gt_of_ne hu with i|i
    · exact mul_neg_of_pos_of_neg (by omega) i
    exact mul_neg_of_neg_of_pos (by omega) i
  rw [show -k u * (-12*(1-3*u)*k u*u)=((1-3*u)*u)*(12*k u^2) by ring]
  exact mul_neg_of_neg_of_pos g (by positivity)

theorem every_level (n : ℤ) : rich n := by
  by_cases h3 : n%3=0
  · obtain ⟨w,rfl⟩ := Int.dvd_of_emod_eq_zero h3
    by_cases hw : w%3=1
    · simpa using (raw (w:=-w) (by omega)).neg
    exact raw hw
  by_cases h1 : n%3=1
  · rw [show n=1-3*(-(n/3)) by omega]
    exact trimmed _
  rw [show n= -(1-3*(n/3+1)) by omega]
  exact (trimmed _).neg

#print axioms seed
#print axioms reduced
#print axioms every_level
end Toric

end ThreeCubesResearch.NX
