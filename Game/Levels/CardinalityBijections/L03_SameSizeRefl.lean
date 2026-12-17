import Game.Doc.CoreObjects
import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 3
Title "反射性"

Introduction "
`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

恒等写像は全単射です。`Equiv.refl` は恒等写像を全単射としてまとめたものです。
"

/-- 反射性。 -/
Statement (α : Type*) : TextII.SameSize α α := by
  Hint "恒等全単射を証人として選びます。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.refl {α}⟩`"
  exact ⟨Equiv.refl α⟩

NewDefinition Equiv.refl
NewTheorem TextII.sameSizeIffBijective

Conclusion "
### 紙の証明
どの元にもそれ自身を対応させる恒等写像を考える。その逆写像も恒等写像であるから、これは全単射である。よってどの集合も自分自身と同じ濃度を持つ。
"
