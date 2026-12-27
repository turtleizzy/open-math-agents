import Dec27IndexSharp

/-! An integral specialization with exactly one factor of three in the level. -/
namespace ThreeCubesResearch.CubicIndex.SimpleThree

def n : ℤ := 65736198957770903083037646386256
def x : ℤ := 39656390406300611
def y : ℤ := -38527974670954195
def z : ℤ := -17295513453652720

def t : ℚ := 13/7
def L : ℚ := -637/4752
def J : ℚ := -324/49
def c : ℚ := -71/13
def r : ℚ := -5564/363
def v : ℚ := 553363/7986
def h : ℚ := 42014340676
def U : ℚ := 211948860884/7891499

theorem data : Vertical t L J c ∧ L*(U-J)=r^3 ∧ 3*v^2=4*L*(c-J)-4*r^3 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> norm_num [t,L,J,c,U,r,v]

theorem recover : (x:ℚ)=h*(U+v*(U-t))/2 ∧ (y:ℚ)=h*(U-v*(U-t))/2 ∧
    (z:ℚ)=h*r*(U-1) ∧ (n:ℚ)=h^3*L*J := by
  norm_num [x,y,z,n,h,U,v,t,r,L,J]

theorem exact_level : x^3+y^3+z^3=n := by
  obtain ⟨ha,hb,hc⟩ := data
  obtain ⟨hx,hy,hz,hn⟩ := recover
  have he := ha.triple hb hc h
  rw [←hx,←hy,←hz,←hn] at he
  exact_mod_cast he

theorem valuation : 3 ∣ n ∧ ¬9 ∣ n := by norm_num [n]

theorem no_pair : ¬Repeated n := by
  apply at_prime (p:=13) (by decide) (by norm_num [n]) (by norm_num [n])
  decide +kernel

#print axioms exact_level
#print axioms valuation
#print axioms no_pair

end ThreeCubesResearch.CubicIndex.SimpleThree
