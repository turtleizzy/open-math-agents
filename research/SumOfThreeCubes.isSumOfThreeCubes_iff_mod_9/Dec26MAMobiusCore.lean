import Dec26MACirculantShift

/-! An integer modulus of the form (A³−B³)/13. The factor left after
A−B is the norm of two explicit integer coordinates. -/
namespace ThreeCubesResearch.Mobius

section
variable {K : Type*} [CommRing K]

def a (S G : K) := 3*(S^3-25*G)
def b (S G : K) := S^3+53*G
def l (S G : K) := S^3-28*G
def h (S G : K) := S^3-64*G
def j (S G : K) := (S^3-64*G)*(S^6-20*S^3*G+343*G^2)
def qx (S G : K) := S^3-19*G
def qz (G : K) := -18*G

theorem factor (S G : K) :
    a S G^3-b S G^3=26*j S G ∧
    l S G^3-729*G^2*S^3=j S G := by
  unfold a b l j
  exact ⟨by ring,by ring⟩

theorem frame (S G : K) :
    a S G-b S G=2*h S G ∧
    4*a S G+b S G=13*qx S G ∧
    a S G-3*b S G=13*qz G ∧
    a S G^2+a S G*b S G+b S G^2=13*(qx S G^2-qx S G*qz G+qz G^2) ∧
    j S G=h S G*(qx S G^2-qx S G*qz G+qz G^2) := by
  unfold a b qx qz h j
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

def sigma (S : K) := S^5+S^4+S^3+S^2+3
def part (S G t p q r : K) :=
  -p*sigma S+56*q*S^3-784*q^2*t+r*S^5-56*r*G*S^2

theorem divided {S G t p q r : K} (hs : S=1+p*t) (hg : G=q*t)
    (hr : p^3=784*q^2*r) :
    S*t*part S G t p q r=1-(1+(p-r)*t)*l S G^2 := by
  unfold part sigma l
  rw [hs,hg]
  linear_combination t^3*hr

theorem inverse {S G t p q r : K} (hs : S=1+p*t) (hg : G=q*t)
    (hr : p^3=784*q^2*r) :
    S*t*(l S G*part S G t p q r+729*(1+(p-r)*t)*q^2*t*S^2)=
       l S G-(1+(p-r)*t)*j S G := by
  rw [←(factor S G).2]
  linear_combination l S G*divided hs hg hr -
    729*(1+(p-r)*t)*S^3*(G+q*t)*hg

end

#print axioms factor
#print axioms frame
#print axioms divided
#print axioms inverse
end ThreeCubesResearch.Mobius
