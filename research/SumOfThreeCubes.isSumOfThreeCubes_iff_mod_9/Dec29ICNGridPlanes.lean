import Dec29ICNGridCorners

/-! All twenty-seven products joining one line from each of the three arrays. -/

namespace ThreeCubesResearch.ICN.FullGrid
variable {F : Type*} [Field F]

namespace World
variable (K : World F)
def turn (i : Fin 3) (v : F) : F := ![v,K.r v,K.r (K.r v)] i
def phase (i : Fin 3) : F := ![1,K.w,K.w^2] i

theorem turnNext (i : Fin 3) (v : F) :
    K.turn (i+1) v = K.r (K.turn i v) := by
  fin_cases i
  · rfl
  · rfl
  · exact (K.rrr _).symm

theorem phaseFixed (i : Fin 3) : K.r (K.phase i) = K.phase i := by
  fin_cases i
  · exact map_one K.r
  · exact K.rw'
  · exact (map_pow K.r _ _).trans (congrArg (fun x => x^2) K.rw')

theorem phaseNext (i : Fin 3) : K.phase (i+1) = K.phase i * K.w := by
  fin_cases i
  · exact (one_mul _).symm
  · exact pow_two _
  · exact K.w3.symm.trans (pow_succ _ _)
end World

namespace Row
variable {K : World F} (D : Row K)

def X (i j : Fin 3) : F := K.turn i (![D.A,D.U,K.c D.U] j)
def Y (k l : Fin 3) : F := K.turn k (![D.B,D.V,K.c D.V] l)
def Z (m p : Fin 3) : F := K.turn m (![D.C,K.c D.W,D.W] p)

def mark (i k m : Fin 3) : Fin 3 := if i=k then m else k

theorem mark_next (i k m : Fin 3) : mark (i+1) (k+1) (m+1) = mark i k m + 1 := by
  simp [mark,ite_add]

def Mixed (i k m : Fin 3) : Prop :=
  let e := mark i k m
  D.X i (k-m)*D.Y k (i-m)*D.Z m (i-k) =
    K.phase (e-i)*D.x + K.phase (e-k)*D.y + K.phase (e-m)*D.z - K.phase e*D.t

private theorem nextMixed {i k m : Fin 3} (h : D.Mixed i k m) :
    D.Mixed (i+1) (k+1) (m+1) := by
  unfold Mixed X Y Z at h ⊢
  dsimp only at h ⊢
  simp only [mark_next,add_sub_add_right_eq_sub,K.turnNext,K.phaseNext]
  have hh := congrArg K.r h
  simp only [map_mul,map_add,map_sub,D.rx,D.ry,D.rz,D.rt,K.phaseFixed] at hh
  rw [hh,mul_assoc]

set_option maxHeartbeats 1200000 in
private theorem zeroMixed (k m : Fin 3) : D.Mixed 0 k m := by
  fin_cases k <;> fin_cases m
  · change D.A*D.B*D.C=1*D.x+1*D.y+1*D.z-1*D.t
    simpa using D.abc
  · change K.c D.U*K.c D.V*K.r D.C=K.w*D.x+K.w*D.y+1*D.z-K.w*D.t
    have h := congrArg K.c D.UCV
    rw [map_mul,map_mul,K.crr,D.cC,map_add,D.cz,map_mul,map_pow,K.cw,
        ← pow_mul,show 2*2=4 by decide,K.w4,map_sub,map_add,D.cx,D.cy,D.ct] at h
    linear_combination h
  · change D.U*D.V*K.r (K.r D.C)=K.w^2*D.x+K.w^2*D.y+1*D.z-K.w^2*D.t
    linear_combination D.UCV
  · change D.U*K.r D.B*D.W=K.w*D.x+1*D.y+K.w*D.z-K.w*D.t
    linear_combination D.UBW
  · change D.A*K.r (K.c D.V)*K.r D.W=K.w*D.x+1*D.y+1*D.z-K.w*D.t
    have h := congrArg K.c D.VW
    rw [map_mul,map_mul,K.cr,D.cA,K.cc,map_sub,map_add,map_add,map_mul,
      map_pow,K.cw,← pow_mul,show 2*2=4 by decide,K.w4,D.cx,D.cy,D.cz,D.ct] at h
    have e := congrArg K.r h
    simp only [map_mul,map_add,map_sub,K.rrr,K.rw',D.rx,D.ry,D.rz,D.rt] at e
    linear_combination e
  · change K.c D.U*K.r D.V*K.r (K.r D.W)=K.w*D.x+1*D.y+K.w^2*D.z-K.w*D.t
    linear_combination D.corner + D.y*K.w3
  · change K.c D.U*K.r (K.r D.B)*K.c D.W=K.w^2*D.x+1*D.y+K.w^2*D.z-K.w^2*D.t
    have h := congrArg K.c D.UBW
    rw [map_mul,map_mul,K.cr,D.cB,map_add,D.cy,map_mul,K.cw,map_sub,map_add,D.cx,
       D.cz,D.ct] at h
    linear_combination h
  · change D.U*K.r (K.r (K.c D.V))*K.r (K.c D.W)=K.w^2*D.x+1*D.y+K.w*D.z-K.w^2*D.t
    linear_combination D.corner_conj + D.y*K.w3 + D.z*K.w4
  · change D.A*K.r (K.r D.V)*K.r (K.r (K.c D.W))=K.w^2*D.x+1*D.y+1*D.z-K.w^2*D.t
    have h := congrArg (fun v => K.r (K.r v)) D.VW
    simp only [map_mul,map_add,map_sub,map_pow,K.rrr,K.rw',D.rx,D.ry,D.rz,D.rt] at h
    linear_combination h

theorem mixed (i k m : Fin 3) : D.Mixed i k m := by
  fin_cases i
  · exact D.zeroMixed k m
  · change D.Mixed (0+1) k m
    simpa only [sub_add_cancel] using D.nextMixed (D.zeroMixed (k-1) (m-1))
  · change D.Mixed (0+1+1) k m
    simpa only [sub_add_cancel] using
      D.nextMixed (D.nextMixed (D.zeroMixed (k-1-1) (m-1-1)))

#print axioms mixed
end Row
end ThreeCubesResearch.ICN.FullGrid
