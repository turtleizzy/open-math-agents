import Dec27IDGeneralContact
import Mathlib.RingTheory.Coprime.Lemmas

/-! A squareclass obstruction with all three shifts rational and unrestricted. -/
namespace ThreeCubesResearch.ID.Translate

structure RationalJet (n A B C U V W d : ℚ) : Prop where
  source : A^3+B^3+C^3=n
  base : U^3+V^3+W^3=n*(1-d)
  first : 3*(U^2*A+V^2*B+W^2*C)=n*(1-d)
  second : 3*(U*A^2+V*B^2+W*C^2)=n*(1-d)

variable {N A B C U V W d : ℚ}

theorem RationalJet.polar (h : RationalJet N A B C U V W d) :
    let X := U+d*A
    let Y := V+d*B
    let Z := W+d*C
    X^3+Y^3+Z^3=N ∧ 3*(X*A^2+Y*B^2+Z*C^2)=N*(1+2*d) ∧
      3*(X^2*A+Y^2*B+Z^2*C)=N*(1+d+d^2) := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · linear_combination h.base + d*h.first + d^2*h.second + d^3*h.source
  · linear_combination h.second + 3*d*h.source
  · linear_combination h.first + 2*d*h.second + 3*d^2*h.source

variable {n D a b c x y z e f : ℤ}

theorem RationalJet.contact (h : RationalJet n ((a:ℚ)/D) ((b:ℚ)/D) ((c:ℚ)/D)
    U V W ((e:ℚ)/f)) (hd : D≠0) (hf : f≠0)
    (hx : (x:ℚ)=U+(e:ℚ)/f*((a:ℚ)/D)) (hy : (y:ℚ)=V+(e:ℚ)/f*((b:ℚ)/D))
    (hz : (z:ℚ)=W+(e:ℚ)/f*((c:ℚ)/D)) : Contact n D a b c x y z e f := by
  have hD : (D:ℚ)≠0 := by exact_mod_cast hd
  have hF : (f:ℚ)≠0 := by exact_mod_cast hf
  obtain ⟨ht,h₁,h₂⟩ := h.polar
  rw [←hx,←hy,←hz] at ht h₁ h₂
  have hs := h.source
  field_simp at hs h₁ h₂
  constructor
  · apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination hs
  · exact_mod_cast ht
  · apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination h₁
  · apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination h₂

theorem RationalJet.square (h : RationalJet n ((a:ℚ)/D) ((b:ℚ)/D) ((c:ℚ)/D) U V W d)
    (hn : n≠0) (hd : 0<D)
    (hx : (x:ℚ)=U+d*((a:ℚ)/D)) (hy : (y:ℚ)=V+d*((b:ℚ)/D))
    (hz : (z:ℚ)=W+d*((c:ℚ)/D)) (hu : IsCoprime D (a*b*c)) (hD : IsCoprime D (3*n)) :
    ∃ r : ℤ, D=r^2 := by
  have he : d=(d.num:ℚ)/(d.den:ℤ) := by rw [Int.cast_natCast,d.num_div_den]
  rw [he] at h hx hy hz
  have hct := h.contact hd.ne' (by exact_mod_cast d.den_ne_zero) hx hy hz
  obtain ⟨r,hr|hr⟩ := hct.square hn hd.ne' d.isCoprime_num_den hu hD
  · exact ⟨r,hr⟩
  · nlinarith [sq_nonneg r]

#print axioms RationalJet.polar
#print axioms RationalJet.contact
#print axioms RationalJet.square

end ThreeCubesResearch.ID.Translate
