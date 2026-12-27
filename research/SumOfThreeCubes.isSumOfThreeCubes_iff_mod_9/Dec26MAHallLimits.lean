import Dec26MAHall

/-! Exact rescalings at the two rational endpoints. The factors on the right
have no poles at zero, so their values give the required limits. -/
namespace ThreeCubesResearch.MAHall
variable {K : Type*} [Field K] [CharZero K]

def rawP (u p v l t : K) :=
  A u p v t^3+3*A u p v t*l*B u p v t/2+3*l^2*C u p v t/8
def rawQ (u p v l t : K) := A u p v t^2+l*B u p v t

def P (w t : K) :=
  rawP (angle w) (slope w) (off (angle w) (slope w)) (g (angle w) (slope w)) t
def Q (w t : K) :=
  rawQ (angle w) (slope w) (off (angle w) (slope w)) (g (angle w) (slope w)) t

def b₁ (s : K) := (s-6)/8
def u₁ (s : K) := 1+s*b₁ s
def a₁ (s : K) := (s-2)/den (-3+s)
def g₁ (s : K) := 3*a₁ s^2*(2*u₁ s+s*a₁ s*(1+2*u₁ s))
def v₁ (s : K) := -b₁ s*u₁ s+a₁ s*(1-2*u₁ s)/2

def A₁ (s : K) :=
  -s^2*b₁ s^3*v₁ s+3*s*b₁ s^2*a₁ s*u₁ s-3*s*a₁ s^2*b₁ s+2*a₁ s^2*u₁ s
def B₁ (s : K) := s*b₁ s^2*v₁ s-2*b₁ s*a₁ s*u₁ s+a₁ s^2
def C₁ (s : K) := -s*b₁ s*v₁ s+a₁ s*u₁ s
def P₁ (s : K) := s*A₁ s^3+3*s*A₁ s*g₁ s*B₁ s/2+3*g₁ s^2*C₁ s/8
def Q₁ (s : K) := A₁ s^2+g₁ s*B₁ s

theorem left_scale (s : K) :
    P (-3+s) 0=s^5*P₁ s ∧ Q (-3+s) 0=s^4*Q₁ s := by
  have ha : slope (-3+s)=s*a₁ s := by unfold slope a₁; ring
  have hu : angle (-3+s)=u₁ s := by unfold angle u₁ b₁; ring
  have hv : off (u₁ s) (s*a₁ s)=s*v₁ s := by unfold v₁ off u₁; ring
  have hg : g (u₁ s) (s*a₁ s)=s^2*g₁ s := by unfold g g₁; ring
  have hA : A (u₁ s) (s*a₁ s) (s*v₁ s) 0=s^2*A₁ s := by unfold A D A₁ u₁; ring
  have hB : B (u₁ s) (s*a₁ s) (s*v₁ s) 0=s^2*B₁ s := by unfold B D B₁ u₁; ring
  have hC : C (u₁ s) (s*a₁ s) (s*v₁ s) 0=s*C₁ s := by unfold C D C₁ u₁; ring
  unfold P Q rawP rawQ P₁ Q₁
  rw [ha,hu,hv,hg,hA,hB,hC]
  constructor <;> ring

theorem left_value : P₁ (0:K)= -27/64 := by
  norm_num [P₁,C₁,g₁,u₁,a₁,den]

def l₂ (s : K) := s^2+2*s+4
def a₂ (s : K) := (s+2)/l₂ s
def b₂ (s : K) := (s-2)/8
def r₂ (s : K) := (s^2+4)/(4*l₂ s)
def d₂ (s : K) := -(s^3+2*s^2+8*s+8)/l₂ s^2
def h₂ (s : K) := (s^5+4*s^4+12*s^3+16*s^2+16*s-32)/(4*l₂ s^3)
def g₂ (s : K) := 3*(s+2)^2/(2*l₂ s^3)
def t₂ (s : K) := slope (-1+s)-1+angle (-1+s)

def A₂ (s : K) := a₂ s^2*(h₂ s+3*a₂ s*r₂ s)
def B₂ (s : K) := a₂ s^2*(d₂ s+2*s*r₂ s)
def C₂ (s : K) := a₂ s*(d₂ s+s*r₂ s)
def P₂ (s : K) := s*A₂ s^3+3*A₂ s*g₂ s*B₂ s/2+3*g₂ s^2*C₂ s/8
def Q₂ (s : K) := s*A₂ s^2+g₂ s*B₂ s

theorem right_data {s : K} (hs : l₂ s≠0) :
    A (angle (-1+s)) (slope (-1+s)) (off (angle (-1+s)) (slope (-1+s))) (t₂ s)
      =s^5*A₂ s ∧
    B (angle (-1+s)) (slope (-1+s)) (off (angle (-1+s)) (slope (-1+s))) (t₂ s)
      =s^3*B₂ s ∧
    C (angle (-1+s)) (slope (-1+s)) (off (angle (-1+s)) (slope (-1+s))) (t₂ s)
      =s^2*C₂ s ∧
    g (angle (-1+s)) (slope (-1+s))=s^6*g₂ s ∧
    slope (-1+s)=s*a₂ s ∧
    D (off (angle (-1+s)) (slope (-1+s))) (t₂ s)=1+s*d₂ s ∧
    t₂ s+1-angle (-1+s)=slope (-1+s) ∧
    t₂ s+angle (-1+s)=s^2*r₂ s-1 := by
  have hl : den (-1+s)=l₂ s := by unfold den l₂;ring
  have ha : slope (-1+s)=s*a₂ s := by unfold slope a₂; rw [hl]; ring
  have hu : angle (-1+s)=s*b₂ s := by unfold angle b₂; ring
  have hg : g (angle (-1+s)) (slope (-1+s))=s^6*g₂ s := by
    rw [leading (by rwa [hl]),hl]
    unfold g₂
    ring
  have hd : D (off (angle (-1+s)) (slope (-1+s))) (t₂ s)=1+s*d₂ s := by
    unfold D off t₂
    rw [ha,hu]
    unfold a₂ b₂ d₂
    field_simp
    unfold l₂
    ring
  have ht : a₂ s+2*b₂ s=s*r₂ s := by
    unfold a₂ b₂ r₂
    field_simp
    unfold l₂
    ring
  have hh : a₂ s*d₂ s+r₂ s=s*h₂ s := by
    unfold a₂ d₂ r₂ h₂
    field_simp
    unfold l₂
    ring
  have hy : t₂ s+1-angle (-1+s)=s*a₂ s := by unfold t₂;rw [ha];ring
  have hj : t₂ s+angle (-1+s)=s^2*r₂ s-1 := by
    unfold t₂
    rw [ha,hu]
    linear_combination s*ht
  have hA : A (angle (-1+s)) (slope (-1+s)) (off (angle (-1+s)) (slope (-1+s))) (t₂ s)
      =s^5*A₂ s := by
    unfold A A₂
    rw [hd,hy,hj,ha,hu]
    linear_combination s^3*a₂ s^2*ht+s^4*a₂ s^2*hh
  have hB : B (angle (-1+s)) (slope (-1+s)) (off (angle (-1+s)) (slope (-1+s))) (t₂ s)
      =s^3*B₂ s := by
    unfold B B₂
    rw [hd,hy,hj,ha]
    ring
  have hC : C (angle (-1+s)) (slope (-1+s)) (off (angle (-1+s)) (slope (-1+s))) (t₂ s)
      =s^2*C₂ s := by
    unfold C C₂
    rw [hd,hy,hj,ha]
    ring
  exact ⟨hA,hB,hC,hg,ha,hd,hy.trans ha.symm,hj⟩

theorem right_scale {s : K} (hs : l₂ s≠0) :
    P (-1+s) (t₂ s)=s^14*P₂ s ∧ Q (-1+s) (t₂ s)=s^9*Q₂ s := by
  obtain ⟨hA,hB,hC,hg,_⟩ := right_data hs
  unfold P Q rawP rawQ P₂ Q₂
  rw [hg,hA,hB,hC]
  constructor <;> ring

theorem right_value : Q₂ (0:K)= -3/256 := by
  norm_num [Q₂,g₂,B₂,d₂,a₂,l₂]

#print axioms left_scale
#print axioms left_value
#print axioms right_scale
#print axioms right_value
end ThreeCubesResearch.MAHall
