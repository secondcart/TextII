import Game.Doc.CoreObjects
import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 3
Title "反射性"

Introduction "
どんな型でも、自分自身との間に全単射を作れますか。空の型にも同じ方法が使えるか考えましょう。
"

/-- 反射性。 -/
Statement (α : Type*) : TextII.SameSize α α := by
  Hint "どの元も動かさずに対応させるには、何を使えますか。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.refl {α}⟩`"
  exact ⟨Equiv.refl α⟩

NewDefinition Equiv.refl
NewTheorem TextII.sameSizeIffBijective

Conclusion "
### 紙の証明
各元をそのまま自分に送る恒等写像は、自分自身を逆写像に持ちます。空の型でもこの規則で全単射が作れるので、濃度の一致は反射的です。
"
