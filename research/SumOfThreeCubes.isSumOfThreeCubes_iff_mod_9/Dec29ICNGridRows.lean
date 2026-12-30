import Dec29ICNGridPlanes
import Dec29ICNGridIntegral

/-! All row and column identities and the integral mixed products. -/

namespace ThreeCubesResearch.ICN.FullGrid
variable {F : Type*} [Field F]
namespace World
variable (K : World F)

theorem turnMul (i : Fin 3) (a b : F) :
    K.turn i (a*b) = K.turn i a*K.turn i b := by
  fin_cases i
  · rfl
  · exact map_mul K.r _ _
  · change K.r (K.r (a*b)) = K.r (K.r a)*K.r (K.r b)
    simp only [map_mul]

theorem turnDiff (i : Fin 3) {t x : F} (ht : K.r t=K.w*t) (hx : K.r x=x) :
    K.turn i (t-x) = K.phase i*t-x := by
  fin_cases i
  · change t-x=1*t-x
    ring
  · change K.r (t-x)=K.w*t-x
    rw [map_sub,ht,hx]
  · change K.r (K.r (t-x))=K.w^2*t-x
    simp only [map_sub,map_mul,hx,ht,K.rw']
    ring

theorem turnThree (i : Fin 3) : K.turn i 3 = 3 := by
  fin_cases i
  · rfl
  · exact map_ofNat K.r 3
  · change K.r (K.r 3) = 3
    rw [map_ofNat,map_ofNat]

theorem nc (a : F) : K.N (K.c a) = K.c (K.N a) := by
  unfold N
  rw [map_mul,K.cadj]

theorem turnAll (a : F) : K.turn 0 a*(K.turn 1 a*K.turn 2 a) = K.N a := rfl
end World

namespace Row
variable {K : World F} (D : Row K)

def Hor (i : Fin 3) : Prop :=
    D.X i 0*(D.X i 1*D.X i 2)=K.phase i*D.t-D.x ∧
    D.Y i 0*(D.Y i 1*D.Y i 2)=K.phase i*D.t-D.y ∧
    D.Z i 0*(D.Z i 1*D.Z i 2)=3*(K.phase i*D.t-D.z)

def Vert (j : Fin 3) : Prop :=
    D.X 0 j*(D.X 1 j*D.X 2 j)=D.y+K.phase j*D.z ∧
    D.Y 0 j*(D.Y 1 j*D.Y 2 j)=D.x+K.phase j*D.z ∧
    D.Z 0 j*(D.Z 1 j*D.Z 2 j)=3*K.phase j*(D.x+K.phase j*D.y)

theorem hor (i : Fin 3) : D.Hor i := by
  unfold Hor X Y Z
  simp only [← K.turnMul]
  change K.turn i (D.A*(D.U*K.c D.U)) = _ ∧ K.turn i (D.B*(D.V*K.c D.V)) = _ ∧
    K.turn i (D.C*(K.c D.W*D.W)) = _
  rw [mul_comm (K.c D.W),D.link,D.normV,D.normW,K.turnMul,K.turnThree,
      K.turnDiff i D.rt D.rx,K.turnDiff i D.rt D.ry,K.turnDiff i D.rt D.rz]
  exact ⟨rfl,rfl,rfl⟩

theorem vert (j : Fin 3) : D.Vert j := by
  unfold Vert X Y Z
  simp only [K.turnAll]
  fin_cases j
  · change K.N D.A=D.y+1*D.z ∧ K.N D.B=D.x+1*D.z ∧ K.N D.C=3*1*(D.x+1*D.y)
    simp only [D.na,D.nb,D.nc,one_mul,mul_one,and_self]
  · change K.N D.U=D.y+K.w*D.z ∧ K.N D.V=D.x+K.w*D.z ∧
      K.N (K.c D.W)=3*K.w*(D.x+K.w*D.y)
    rw [D.nu,D.NV,K.nc,D.NW]
    simp only [map_mul,map_add,map_pow,map_ofNat,D.cx,D.cy,K.cw,← pow_mul,
      show 2*2=4 by decide,K.w4,and_self]
  · change K.N (K.c D.U)=D.y+K.w^2*D.z ∧ K.N (K.c D.V)=D.x+K.w^2*D.z ∧
      K.N D.W=3*K.w^2*(D.x+K.w^2*D.y)
    rw [D.conjNU,K.nc,D.NV,D.NW]
    simp only [map_mul,map_add,D.cx,D.cz,K.cw,and_self]

def Entries (S : Subring F) : Prop :=
  ∀ i j, D.X i j ∈ S ∧ D.Y i j ∈ S ∧ D.Z i j ∈ S

theorem grid [CharZero F] {S : Subring F} (h : D.Integral S) :
    D.Entries S ∧ (∀ i, D.Hor i) ∧ (∀ j, D.Vert j) ∧ ∀ i k m, D.Mixed i k m := by
  refine ⟨?_,D.hor,D.vert,D.mixed⟩
  intro i j
  have turn (a : F) (ha : a ∈ S) : K.turn i a ∈ S := by
    fin_cases i
    · exact ha
    · exact h.rot ha
    · exact h.rot (h.rot ha)
  unfold X Y Z
  refine ⟨turn _ ?_,turn _ ?_,turn _ ?_⟩
  · fin_cases j
    · exact h.ha
    · exact h.hu
    · exact h.bar h.hu
  · fin_cases j
    · exact h.hb
    · exact h.getV
    · exact h.bar h.getV
  · fin_cases j
    · exact h.hc
    · exact h.bar h.getW
    · exact h.getW

#print axioms hor
#print axioms vert
#print axioms grid
end Row
end ThreeCubesResearch.ICN.FullGrid
