import Dec27IDBitangent
import CubicGapPell

/-! A single solvable finite congruence gives unbounded levels in both directions. -/
namespace ThreeCubesResearch.IDBitangent

variable {M n u k h y H X V : ℤ}

def Pell (u M X V : ℤ) :=
    X^2+1=(u^2+1)*V^2 ∧ X ≡ u [ZMOD M] ∧ 0<V

theorem opposite (hm : 0<M) (hu : 0<u) (H : ℤ) :
    ∃ X V W T : ℤ, Pell u M X V ∧ Pell u M W T ∧ H<X ∧ W< -H := by
  have hd : 0<u^2+1 := by positivity
  have hs : ¬IsSquare (u^2+1) := by
    rintro ⟨k,hk⟩
    have h₁ : u < |k| := by nlinarith [sq_abs k,abs_nonneg k]
    have h₂ : u+1≤|k| := by omega
    nlinarith [sq_abs k]
  obtain ⟨p,q,hp,hq,hq',hp',⟨a,ha⟩,⟨b,hb⟩⟩ :=
    CubicGapPell.large_solution hd hs hm (2*|H|)
  have pp : 0<p := by omega
  have huq : 0<u*q := by positivity
  have ht : 0<p-u*q := by nlinarith
  have ht' : 2*u*(p-u*q)≤q := by
    have h : 1≤(p-u*q)^2 := by nlinarith
    have hz : (2*u*(p-u*q))*q≤q*q := by nlinarith only [h,hp]
    exact le_of_mul_le_mul_right hz hq'
  refine ⟨u*p+(u^2+1)*q,p+u*q,u*p-(u^2+1)*q,p-u*q,
    ⟨?_,?_,by positivity⟩,⟨?_,?_,ht⟩,?_,?_⟩
  · linear_combination -hp
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-u*a-(u^2+1)*b, by linear_combination -u*ha-(u^2+1)*hb⟩
  · linear_combination -hp
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-u*a+(u^2+1)*b, by linear_combination -u*ha+(u^2+1)*hb⟩
  · nlinarith [le_abs_self H,show 0<u*p by positivity,
      show 0≤u^2*q by positivity]
  nlinarith [le_abs_self H]

structure Near (n M s G m : ℤ) : Prop where
  mod : m ≡ n [ZMOD M]
  triple : ∃ x y z : ℤ, x+y=s ∧ x^3+y^3+z^3=m ∧ |m|^3≤G*(x-y)

def gain (h k y u : ℤ) := (|C h k y|+L k y)^3*(u^2+1)

theorem shot (hk : 0<k) (hy : 0<y) (hh : 2*h=k*(u^2+1))
    (hn : C h k y-L k y*u ≡ n [ZMOD M]) (hp : Pell u M X V) (hx : 18≤|X|) :
    Near n M (2*h) (gain h k y u) (C h k y-L k y*X) := by
  obtain ⟨hp,hu,hv⟩ := hp
  constructor
  · exact ((Int.ModEq.refl _).sub (hu.mul_left _)).trans hn
  refine ⟨_,_,_,?_,transfer (y:=y) hp hh,?_⟩
  · ring
  rw [show h+3*k*y^3*V*f X-(h-3*k*y^3*V*f X)=6*k*y^3*V*f X by ring]
  exact bound hp (by positivity) hv hk hy hx

theorem both (hm : 0<M) (hu : 0<u) (hk : 0<k) (hy : 0<y) (hh : 2*h=k*(u^2+1))
    (hn : C h k y-L k y*u ≡ n [ZMOD M]) (H : ℤ) :
    ∃ m l : ℤ, m< -H ∧ H<l ∧ Near n M (2*h) (gain h k y u) m ∧
      Near n M (2*h) (gain h k y u) l := by
  obtain ⟨X,V,W,T,hx,hw,x,w⟩ := opposite hm hu (18+|C h k y|+|H|)
  have ca := abs_nonneg (C h k y)
  have ha := abs_nonneg H
  have cb := le_abs_self (C h k y)
  have cc := neg_le_abs (C h k y)
  have hb := le_abs_self H
  have xb := le_abs_self X
  have wb := neg_le_abs W
  have x0 : 0<X := by omega
  have w0 : W<0 := by omega
  have hL : 1≤L k y := by
    have h : 0<L k y := by unfold L; positivity
    omega
  refine ⟨_,_,?_,?_,shot hk hy hh hn hx (by omega),shot hk hy hh hn hw (by omega)⟩
  · have hx' : X≤L k y*X := by nlinarith
    omega
  have hw' : L k y*W≤W := by nlinarith
  omega

#print axioms opposite
#print axioms shot
#print axioms both
end ThreeCubesResearch.IDBitangent
