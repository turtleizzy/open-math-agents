import MixedSliceHallDescent

/-! The rational-kernel 3-isogeny and the chord transform in
integral coordinates for the three roots j, j+3h, -2j-3h. -/
namespace ThreeCubesResearch.MixedResolventChord

open HardQuadraticSecant (Mark On Aligned)

variable {K : Type*} [CommRing K]

def r (j h : K) : K := -2*j-3*h
def D (j h : K) : K := r j h * (j+3*h) * j
def d (j h : K) : K := j^2+3*j*h+3*h^2
def vandermonde (j h : K) : K := (r j h-(j+3*h))*(r j h-j)*(3*h)
def A (j h : K) : K := -j^3-6*j^2*h-9*j*h^2-3*h^3
def B (j h : K) : K := -j^3-3*j^2*h+3*h^3
def level (j h m : K) : K := m^3+D j h
def e (j h m : K) : K := r j h*d j h-m^3
def input (j h m : K) : Mark K := ⟨A j h,B j h,m*d j h,d j h⟩
def companion (j h m : K) : Mark K := ⟨r j h*(B j h+m^3),
  r j h*(A j h+m^3),-m*(r j h*d j h+level j h m),e j h m⟩
def residual (j h m : K) : Mark K := ⟨-(j+3*h)*m^3+3*r j h*h^3,
  -j*m^3-3*r j h*h^3,m^4-3*r j h*h^2*m,m^3⟩
def integral (j m k : K) : Mark K :=
  ⟨-(j+3*m*k)+3*r j (m*k)*k^3,-j-3*r j (m*k)*k^3,m-3*r j (m*k)*k^2,1⟩

theorem input_on (j h m : K) : On (level j h m) (input j h m) := by
  unfold On level input A B d D r; ring

theorem companion_on (j h m : K) : On (level j h m) (companion j h m) := by
  unfold On level companion level A B e D d r; ring

theorem residual_on (j h m : K) : On (level j h m) (residual j h m) := by
  unfold On residual level D r; ring

theorem aligned (j h m : K) :
    Aligned (input j h m) (companion j h m) (residual j h m) := by
  unfold Aligned input companion residual A B e level D d r
  exact ⟨by ring,by ring,by ring⟩

theorem integral_on (j m k : K) : On (level j (m*k) m) (integral j m k) := by
  unfold On level integral D r; ring

theorem integral_aligned (j m k : K) :
    Aligned (input j (m*k) m) (companion j (m*k) m) (integral j m k) := by
  unfold Aligned input companion integral A B e level D d r
  exact ⟨by ring,by ring,by ring⟩

theorem denominator_coprime {j h m : K} (v : IsCoprime (d j h) m) :
    IsCoprime (input j h m).den (companion j h m).den := by
  obtain ⟨x,y,w⟩ := (show IsCoprime (d j h) (m^3) from v.pow_right)
  exact ⟨x+r j h*y,-y,by change _*(d j h)+_*(r j h*d j h-m^3)=1; linear_combination w⟩

theorem intrinsic (j h : K) :
    A j h+B j h=D j h ∧ (A j h)^2-(A j h)*(B j h)+(B j h)^2=(d j h)^3 ∧
      9*(B j h-A j h)=vandermonde j h := by
  unfold A B D d r vandermonde r
  exact ⟨by ring,by ring,by ring⟩

theorem thue_target (j m k : K) :
    4*level j (m*k) m = (r j (m*k))^3-9*k^2*(r j (m*k))*m^2+4*m^3 := by
  unfold level D r; ring

def isoX (j h : K) : K := -4*(j+3*h)*j
def isoY (j h : K) : K := 4*(j+3*h)*j*(3*h)

theorem isogeny_identities (j h : K) :
    (isoY j h)^2=(isoX j h)^3+16*(D j h)^2 ∧
    (isoX j h)^3+64*(D j h)^2=12*d j h*(isoX j h)^2 ∧
    isoY j h*((isoX j h)^3-128*(D j h)^2)=4*vandermonde j h*(isoX j h)^3 ∧
    (4*vandermonde j h)^2=(12*d j h)^3-432*(D j h)^2 := by
  unfold isoX isoY D d vandermonde r
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem outside_binary_61 :
    ∀ u : Fin 61, (((u.val : ℤ)^3-18*(u.val : ℤ)^2+2)%61) ≠ 0 := by decide

theorem other_hard_sample :
    let P : Mark ℤ := ⟨361,-179,61,61⟩
    let Q : Mark ℤ := ⟨-89,181,61,31⟩
    let R : Mark ℤ := ⟨-2201,2200,244,1⟩
    On 183 P ∧ On 183 Q ∧ On 183 R ∧ Aligned P Q R ∧ IsCoprime P.den Q.den := by
  dsimp [On,Aligned]
  exact ⟨by norm_num,by norm_num,by norm_num,⟨by norm_num,by norm_num,by norm_num⟩,
    -1,2,by norm_num⟩

end ThreeCubesResearch.MixedResolventChord
