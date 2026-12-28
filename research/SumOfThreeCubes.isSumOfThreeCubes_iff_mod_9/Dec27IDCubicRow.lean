import Dec27IDCubicPrimitive

/-! Every primitive integral output of this row has restricted index support. -/
namespace ThreeCubesResearch.IDCubic

section
variable {w r h e i j c d b k m l t s x : ℤ}

private theorem first {a : ℤ} (hr : r≠0) (hij : i*j≠0)
    (hp : r*t*(t-d)=b*(2*r*d-3*e^2))
    (hn : c*(r*(d-b)-3*e^2)= -3*h*i*j)
    (hc : c*(e^3+r^3*b)= -(i*j*k))
    (ha : r*a=(r*d+3*e^2)*h+3*e*k)
    (hx : -9*w*i*j*b*x=c*(t^3+(9*r*e-3*d)*b*t-d*b*(d+b))) :
    3*r*w*b*x=a*t+d*b*h := by
  apply mul_left_cancel₀ (show -3*r*(i*j)≠0 by exact mul_ne_zero (mul_ne_zero (by decide) hr) hij)
  linear_combination r^2*hx+r*c*(t+d)*hp+(t*(r*d+3*e^2)+r*b*d)*hn+
    9*e*t*hc+3*i*j*t*ha

private theorem second (hw : w≠0) (hb : b≠0) (hij : i*j≠0)
    (hp : r*t*(t-d)=b*(2*r*d-3*e^2))
    (hn : c*(r*(d-b)-3*e^2)= -3*h*i*j)
    (hs : i*j*(w*s+k)=r*e*c*(t-d-b))
    (hx : 3*r*w*b*x=(d*h+3*m*e)*t+d*b*h)
    (hl : m*k+h*(d*h+3*m*e)=w*l) :
    r*x*(w*s+k)+e*(m*s+l)=0 := by
  have ht : (w*s+k)*(t+b)= -3*e*b*h := by
    apply mul_left_cancel₀ hij
    linear_combination (t+b)*hs+e*c*hp+e*b*hn
  apply mul_left_cancel₀ (show 3*b*w≠0 by exact mul_ne_zero (mul_ne_zero (by decide) hb) hw)
  linear_combination (w*s+k)*hx+(d*h+3*m*e)*ht-3*b*e*hl

end

variable {n r g h b t s x : ℤ}

structure Row (n r g h b t s x : ℤ) : Prop where
  nonzero : r*b*W n g h*(I n r g*J n r h)≠0
  cube : C n r g h*b=U n r g h
  mark : r*t*(t-D n r g h)=b*(2*r*D n r g h-3*E n r g h^2)
  sum : I n r g*J n r h*(W n g h*s+K n r g h)=r*E n r g h*C n r g h*(t-D n r g h-b)
  value : -9*W n g h*I n r g*J n r h*b*x=C n r g h*
    (t^3+(9*r*E n r g h-3*D n r g h)*b*t-D n r g h*b*(D n r g h+b))

theorem Row.equations (p : Row n r g h b t s x) :
    constraint n r g h s=0 ∧ relation n r g h s x=0 := by
  obtain ⟨hw,hij⟩ := mul_ne_zero_iff.mp p.nonzero
  obtain ⟨hrb,hw⟩ := mul_ne_zero_iff.mp hw
  obtain ⟨hr,hb⟩ := mul_ne_zero_iff.mp hrb
  constructor
  · exact eliminate hij p.cube (norm n r g h) (by linear_combination p.mark) p.sum
  · have hn : C n r g h*(r*(D n r g h-b)-3*E n r g h^2)= -3*h*I n r g*J n r h := by
      linear_combination norm n r g h-r*p.cube
    have hc : C n r g h*(E n r g h^3+r^3*b)= -(I n r g*J n r h*K n r g h) := by
      linear_combination constant n r g h+r^3*p.cube
    apply second hw hb hij p.mark hn p.sum
    · apply first hr hij p.mark hn hc _ p.value
      unfold D E K M
      ring
    · unfold M K D E W L
      ring


set_option maxHeartbeats 1500000 in
private theorem scale (n r g h s x m : ℤ) :
    constraint n (m*r) (m*g) (m*h) s=m^12*constraint n r g h s ∧
    relation n (m*r) (m*g) (m*h) s x=m^4*relation n r g h s x := by
  unfold constraint relation quad U A B C D E I J W K M L
  constructor <;> ring

theorem Row.scaled_support {m q G H : ℤ}
    (p : Row n (m*r) (m*g) (m*h) b t s x)
    (eg : g=q*G) (eh : h=q*H) (cr : IsCoprime q r) (cg : IsCoprime G H) :
    IsCoprime g h ∧ W n g h ∣ I n r g^2 := by
  have nw : W n (m*g) (m*h)≠0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp p.nonzero).1).2
  rw [show W n (m*g) (m*h)=m^3*W n g h by unfold W; ring] at nw
  obtain ⟨hm,hw⟩ := mul_ne_zero_iff.mp nw
  have mn : m≠0 := by intro e; simp [e] at hm
  have nq : q≠0 := by
    intro hq
    apply hw
    simp [W,eg,eh,hq]
  obtain ⟨a,c⟩ := p.equations
  obtain ⟨sa,sc⟩ := scale n r g h s x m
  have ca := (mul_eq_zero.mp (sa.symm.trans a)).resolve_left (pow_ne_zero 12 mn)
  have cb := (mul_eq_zero.mp (sc.symm.trans c)).resolve_left (pow_ne_zero 4 mn)
  obtain ⟨j,hj⟩ := (primitive eg eh nq cr cg ca cb).dvd (a:=1)
  have cop : IsCoprime g h := by
    obtain ⟨u,v,e⟩ := cg
    rw [eg,eh]
    exact ⟨u*j,v*j,by linear_combination j*q*e-hj⟩
  exact ⟨cop,constraint_support hw cop ca⟩

#print axioms Row.equations
#print axioms Row.scaled_support
end ThreeCubesResearch.IDCubic
