import Dec26MACirculantPoint

/-! Integral vectors in a larger plane lattice, parametrized by a rational
conic. At C = 1 the parameters B and h are free. -/
namespace ThreeCubesResearch.Circulant

section
variable {K : Type*} [CommRing K]

theorem ratio {u v w m : K} (hp : u^3+v^3+w^3=m^3) :
    (u+v)*(na u v w m+ne u v w m+ns u v w m)=(m-w)*nt w m := by
  unfold na ne ns nt link
  linear_combination (m-w)*hp

def outX (H U V b k : K) := H*U*b+(V^2-U^2)*k
def outY (H U V b k : K) := H*V*b-U*(U+V)*k
def outZ (U w q b k : K) := w*b+q*U*k

theorem enlarge (H U V w q b k : K) :
    let u := H*U
    let v := H*V
    let m := w+H*q
    let r := H^2*b-H*U*k
    H^2*outX H U V b k=u*r+v^2*k ∧
    H^2*outY H U V b k=v*r-u^2*k ∧
    H^2*outZ U w q b k=w*r+m*u*k := by
  dsimp only
  unfold outX outY outZ
  exact ⟨by ring,by ring,by ring⟩

theorem conic {ρ B C h U V w : K} (hp : ρ*C^2=1+3*B^2)
    (hs : U+V=ρ) (hd : U-V=ρ*B+3*C*h^3)
    (hw : 2*w=ρ^2*C+9*(B-1)*h^3) :
    4*(U^3+V^3)=(2*w+9*h^3)^2+27*h^6 := by
  rw [show 4*(U^3+V^3)=(U+V)^3+3*(U+V)*(U-V)^2 by ring,hs,hd,hw]
  linear_combination (27*h^6-ρ^3)*hp

theorem conic_point [IsDomain K] [CharZero K] {ρ B C h U V w : K}
    (hp : ρ*C^2=1+3*B^2) (hs : U+V=ρ) (hd : U-V=ρ*B+3*C*h^3)
    (hw : 2*w=ρ^2*C+9*(B-1)*h^3) :
    (3*h*U)^3+(3*h*V)^3+w^3=(w+9*h^3)^3 := by
  apply mul_left_cancel₀ (by norm_num : (4:K)≠0)
  linear_combination 27*h^3*conic hp hs hd hw

theorem enlarged_plane [IsDomain K] {H U V w q : K}
    (hp : (H*U)^3+(H*V)^3+w^3=(w+H*q)^3) (hh : H≠0) (b k : K) :
    let u := H*U
    let v := H*V
    let m := w+H*q
    na u v w m*outX H U V b k+ne u v w m*outY H U V b k+
      nt w m*outZ U w q b k=0 := by
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 2 hh)
  obtain ⟨hx,hy,hz⟩ := enlarge H U V w q b k
  have he := plane hp (H^2*b-H*U*k) k
  rw [←hx,←hy,←hz] at he
  linear_combination he

end

#print axioms ratio
#print axioms enlarge
#print axioms conic
#print axioms conic_point
#print axioms enlarged_plane
end ThreeCubesResearch.Circulant
