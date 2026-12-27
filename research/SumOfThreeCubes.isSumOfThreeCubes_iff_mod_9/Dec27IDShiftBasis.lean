import Dec27IDShift
import Dec27CubicPell

/-! Four fixed norm-one directions simultaneously control a scalar displacement
and the total change in the three coordinates. -/
namespace ThreeCubesResearch.IDShift
open NormGrid

def base (d : ℤ) : Vec ℤ := ⟨d,0,0⟩
def rootMove (n : ℤ) (A U : Vec ℤ) (h : ℤ) : Vec ℤ :=
  ⟨A.r+n*h*U.s,A.s+n*h*U.t,A.t+h*U.r⟩

variable {n : ℤ} {U : Vec ℤ}

theorem adj_unit (h : N n U=1) : N n (adj n U)=1 := by
  rw [show N n (adj n U)=(N n U)^2 by unfold N adj;ring,h,one_pow]

theorem rooted (h : N n U=1) (A : Vec ℤ) (k : ℤ) :
    mul n (rootMove n A U k) (adj n U) =
    rootMove n (mul n A (adj n U)) (base 1) k := by
  unfold N at h
  apply Vec.ext <;> simp only [rootMove,base,mul,adj]
  · ring
  · ring
  · linear_combination k*h

def jump (n : ℤ) (U : Vec ℤ) := n*(U.s^3-n*U.t^3)
def delta (n : ℤ) (U : Vec ℤ) := 3*((adj n U).r-U.r)
def direct (n : ℤ) (U : Vec ℤ) := U.t*(adj n U).r-U.r*(adj n U).t+(adj n U).t-U.t

theorem basis (hn : ReciprocalPlane.Noncube n) :
    ∃ U, N n U=1 ∧ jump n U≠0 ∧ delta n U≠0 := by
  obtain ⟨a,b,c,hu,hne⟩ := ReciprocalPlane.cubic_pell hn (by decide : (1:ℤ)≠0)
  have h0 : n≠0 := by simpa using hn 0
  refine ⟨⟨a,b,c⟩,hu.1,?_,?_⟩
  · apply mul_ne_zero h0
    intro he
    have hc : c=0 := hn.homogeneous (sub_eq_zero.mp he).symm
    have hb : b=0 := by simpa [hc] using (show b^3-n*c^3=0 from he)
    exact hne.elim (fun f => f hb) (fun f => f hc)
  intro he
  have h := hu.1
  apply ReciprocalPlane.norm_ne hn (r:=a-1) hne
  simp only [delta,adj] at he
  unfold ReciprocalPlane.norm at h ⊢
  linear_combination h-he

theorem span (n d g k : ℤ) (U : Vec ℤ) :
    ∃ h i j l : ℤ,
      rootMove n (rootMove n (rootMove n (rootMove n (base d) (base 1) h)
        U i) (adj n U) j) (mul n U U) l = base (d+jump n U*g) ∧
      h+i+j+l=direct n U*g+delta n U*k := by
  let V := adj n U
  refine ⟨(U.t*V.r-U.r*V.t)*g+3*V.r*k,V.t*g-3*U.r*k,-U.t*g-k,k,?_,?_⟩
  · apply Vec.ext <;> simp only [rootMove,base,V,adj,mul,jump] <;> ring
  · dsimp [direct,delta,V];ring

theorem control (hn : ReciprocalPlane.Noncube n) :
    ∃ (U : Vec ℤ) (M : ℤ), M≠0 ∧ N n U=1 ∧ N n (adj n U)=1 ∧ N n (mul n U U)=1 ∧
    ∀ D T : ℤ, M∣1-D → M∣T →
    ∃ h i j l : ℤ,
      rootMove n (rootMove n (rootMove n (rootMove n (base D) (base 1) h)
        U i) (adj n U) j) (mul n U U) l = base 1 ∧ h+i+j+l=T := by
  obtain ⟨U,hu,hd,he⟩ := basis hn
  refine ⟨U,jump n U*delta n U,mul_ne_zero hd he,hu,adj_unit hu,by rw [NormGrid.norm_mul,hu,mul_one],?_⟩
  rintro D T ⟨p,hp⟩ ⟨q,hq⟩
  obtain ⟨h,i,j,l,heq,hs⟩ := span n D (delta n U*p) (jump n U*q-direct n U*p) U
  refine ⟨h,i,j,l,?_,?_⟩
  · rw [heq,show D+jump n U*(delta n U*p)=1 by linear_combination -hp]
  · rw [hs,hq];ring

#print axioms rooted
#print axioms basis
#print axioms control

end ThreeCubesResearch.IDShift
