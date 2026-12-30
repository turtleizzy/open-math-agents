import Dec29ICNGridMinor

/-! A Bézout step for clearing the two new relative norms. -/

namespace ThreeCubesResearch.ICN.FullGrid
variable {F : Type*} [Field F] {K : World F}

theorem two_mem (S : Subring F) : (2:F) ∈ S := by
  simp

theorem three_mem (S : Subring F) : (3:F) ∈ S := by
  convert S.add_mem (two_mem S) S.one_mem using 1
  norm_num

theorem clear (S : Subring F) (v x b u : F) (hx : x ∈ S)
    (c₁ : ∃ r ∈ S, ∃ q ∈ S, ∃ l ∈ S, r*x+q*b+l*u=1)
    (c₂ : ∃ a ∈ S, ∃ g ∈ S, a*3+g*u=1)
    (hu : u*v ∈ S) (hb : 3*b*v ∈ S) (h2 : 3*x^2*v ∈ S) :
    v ∈ S := by
  obtain ⟨r,hr,q,hq,l,hl,h₁⟩ := c₁
  obtain ⟨a,ha,g,hg,h₂⟩ := c₂
  have eq : v = a*r^2*(3*x^2*v)+a*q*(1+r*x)*(3*b*v)+
      (g+3*a*l*(1+r*x))*(u*v) := by
    linear_combination -v*h₂ -3*a*v*(1+r*x)*h₁
  rw [eq]
  repeat' first | assumption | exact S.one_mem | exact three_mem S |
    apply S.add_mem | apply S.mul_mem | apply S.pow_mem

namespace Row
variable (D : Row K) (S : Subring F)

def PiC : Prop := ∃ a ∈ S, (1-K.w)*a = D.C*K.r D.C
def Local : Prop := ∃ a ∈ S, ∃ g ∈ S, a*3+g*K.N D.U=1
def Primitive : Prop := ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a*D.x+b*D.y+c*D.z = 1

theorem piC_of_parts {q j theta k : F} (hw : K.w ∈ S)
    (hq : q ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ht : theta ∈ S)
    (hC : D.C=3*q+theta*j) (rt : K.r theta=K.w*theta) (rq : K.r q=q)
    (rj : K.r j ∈ S) (exp : (1-K.w)*k=theta^2) : D.PiC S := by
  refine ⟨(1-K.w^2)*q*(3*q+theta*j+K.w*theta*K.r j)+K.w*k*j*K.r j,?_,?_⟩
  · repeat' first | assumption | exact S.one_mem | exact three_mem S |
      apply S.add_mem | apply S.mul_mem | apply S.pow_mem | apply S.sub_mem
  rw [hC,map_add,map_mul,map_mul,map_ofNat,rt,rq]
  linear_combination
    q*(3*q+theta*j+K.w*theta*K.r j)*(K.w3-K.cyc)+K.w*j*K.r j*exp

theorem local_of_marks {e b c : F} (hw : K.w ∈ S) (he : e ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (e2 : e^2=1) (hy : D.y=e+3*b) (hz : D.z=e+3*c) :
    D.Local S := by
  refine ⟨e*K.w*(b+K.w*c),?_, -e*K.w,?_,?_⟩
  · exact S.mul_mem (S.mul_mem he hw) (S.add_mem hb (S.mul_mem hw hc))
  · exact S.mul_mem (S.neg_mem he) hw
  rw [D.nu,hy,hz]
  linear_combination -e^2*K.cyc+e2

structure Integral : Prop where
  hw : K.w ∈ S
  rot : ∀ {z : F}, z ∈ S → K.r z ∈ S
  bar : ∀ {z : F}, z ∈ S → K.c z ∈ S
  hx : D.x ∈ S
  ht : D.t ∈ S
  ha : D.A ∈ S
  hb : D.B ∈ S
  hc : D.C ∈ S
  hu : D.U ∈ S
  cross : D.PiC S
  loc : D.Local S
  prim : D.Primitive S

namespace Integral
variable {D S} (h : D.Integral S)
include h
theorem adj {a : F} (ha : a ∈ S) : K.adj a ∈ S :=
  S.mul_mem (h.rot ha) (h.rot (h.rot ha))

theorem localU : ∃ a ∈ S, ∃ g ∈ S, a*3+g*D.U=1 := by
  obtain ⟨a,ha,g,hg,eq⟩ := h.loc
  refine ⟨a,ha,g*K.adj D.U,S.mul_mem hg (h.adj h.hu),?_⟩
  unfold World.N at eq
  linear_combination eq

theorem primeV :
    ∃ r ∈ S, ∃ q ∈ S, ∃ l ∈ S, r*D.x+q*(D.x+D.y)+l*D.U=1 := by
  obtain ⟨a,ha,b,hb,c,hc,eq⟩ := h.prim
  have hw2 := S.pow_mem h.hw 2
  have adj := h.adj h.hu
  refine ⟨a-b+K.w^2*c,?_,b-K.w^2*c,?_,K.w^2*c*K.adj D.U,?_,?_⟩
  · exact S.add_mem (S.sub_mem ha hb) (S.mul_mem hw2 hc)
  · exact S.sub_mem hb (S.mul_mem hw2 hc)
  · exact S.mul_mem (S.mul_mem hw2 hc) adj
  have nu := D.nu
  unfold World.N at nu
  linear_combination eq + K.w^2*c*nu + c*D.z*K.w3

theorem primeW :
    ∃ r ∈ S, ∃ q ∈ S, ∃ l ∈ S, r*D.x+q*(D.x+D.z)+l*D.U=1 := by
  obtain ⟨a,ha,b,hb,c,hc,eq⟩ := h.prim
  refine ⟨a+K.w*b-c,?_,c-K.w*b,?_,b*K.adj D.U,?_,?_⟩
  · exact S.sub_mem (S.add_mem ha (S.mul_mem h.hw hb)) hc
  · exact S.sub_mem hc (S.mul_mem h.hw hb)
  · exact S.mul_mem hb (h.adj h.hu)
  have nu := D.nu
  unfold World.N at nu
  linear_combination eq + b*nu

end Integral
end Row
#print axioms clear
#print axioms Row.piC_of_parts
#print axioms Row.local_of_marks
#print axioms Row.Integral.primeV
#print axioms Row.Integral.primeW
end ThreeCubesResearch.ICN.FullGrid
