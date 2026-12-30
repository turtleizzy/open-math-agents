import Dec30NXDuoGrid

/-! Two integral polynomial points of degree fourteen, with primitivity and simple residues at multiples of nine. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Degree14

def f (w : ℤ) := w^6-4*w^5+2*w^4+5*w^3-w^2-w+1
def g (w : ℤ) := w^4-w^3-3*w^2-w+1
def H (w : ℤ) := (w+1)*f w
def J (w : ℤ) := (w+1)*g w
def A (w : ℤ) := H w ^ 2
def B (w : ℤ) := -(g w)^2*f w
def C (w : ℤ) := (w*(2-w))^3*J w
def D (w : ℤ) := w*(w-2)*H w*g w

theorem row (w : ℤ) : Row (3*w) (A w) (B w) (C w) (D w) := by
  constructor
  · unfold A B C H J f g; ring
  unfold A B C D H J
  ring

theorem residues {w : ℤ} (hw : 3 ∣ w) :
    3*w ∣ A w-1 ∧ 3*w ∣ -B w-1 ∧ 3*w ∣ J w-1 := by
  have l : 3*w ∣ w^2 := by rw [sq];exact mul_dvd_mul hw (dvd_refl _)
  have h : w^2 ∣ H w-1 :=
    ⟨w^5-3*w^4-2*w^3+7*w^2+4*w-2,by unfold H f;ring⟩
  have j : w^2 ∣ J w-1 := ⟨w^3-4*w-4,by unfold J g;ring⟩
  have a : 3*w ∣ A w-1 := by
    rw [show A w-1=(H w-1)*(H w+1) by unfold A;ring]
    exact dvd_mul_of_dvd_left (l.trans h) _
  have c : 3*w ∣ C w := by
    refine l.trans ⟨w*(2-w)^3*J w,?_⟩
    unfold C;ring
  refine ⟨a,?_,l.trans j⟩
  have z : -B w-1 = (A w-1)+C w-3*w := by linear_combination -(row w).level
  rw [z]
  exact dvd_sub (dvd_add a c) (dvd_refl _)

theorem mixed {w : ℤ} (h : 3≤w) (hw : 3 ∣ w) :
    Mixed (3*w) (A w) (B w) (C w) (D w) := by
  have q : 0<w := by omega
  have i : 0<w-2 := by omega
  have j : 0≤w-3 := by omega
  have r : 0<f w := by
    rw [show f w=(w-3)^6+14*(w-3)^5+77*(w-3)^4+209*(w-3)^3+
      287*(w-3)^2+182*(w-3)+43 by unfold f;ring]
    positivity
  have s : 0<g w := by
    rw [show g w=(w-3)^4+11*(w-3)^3+42*(w-3)^2+62*(w-3)+25 by unfold g;ring]
    positivity
  have dn : 0<D w := by unfold D H;positivity
  have cn : C w<0 := by
    rw [show C w= -((w*(w-2))^3*J w) by unfold C;ring]
    unfold J
    exact neg_neg_of_pos (by positivity)
  refine ⟨row w,?_,dn.ne',mul_neg_of_neg_of_pos cn dn⟩
  obtain ⟨k,hk⟩ := (residues hw).1
  exact ⟨1-k,-k,-k,by linear_combination hk-k*(row w).level⟩

theorem second (w : ℤ) :
    let a := w^3-w^2+2*w+1
    let b := w^4-w^3+2*w^2+2*w+1
    let c := w^5-w^4+2*w^3+w^2+w-1
    Row (3*w) (w^3*a*b^2) (-b*c^2) (-a^2*c) (w*a*b*c) := by
  dsimp
  constructor <;> ring

#print axioms row
#print axioms residues
#print axioms mixed
#print axioms second

end Toric.Degree14

end ThreeCubesResearch.NX
