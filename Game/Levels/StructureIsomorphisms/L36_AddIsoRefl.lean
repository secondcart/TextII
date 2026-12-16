import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 36
Title "加法同型関係の反射性"

Introduction "
加法を保つ全単射が存在することを二つの型の間の関係とみます。恒等写像、逆写像、合成写像のどれが必要か考えます。

ここで示すのは `TextII.AddIsoExists α α` です。
"

/-- 加法同型関係の反射性。 -/
Statement (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  Hint (strict := true) "目標は `TextII.AddIsoExists {α} {α}` です。恒等写像は加法同型です。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨AddEquiv.refl {α}⟩`"
  exact ⟨AddEquiv.refl α⟩

NewDefinition TextII.AddIsoExists
NewTheorem TextII.sameSizeNotOrder AddEquiv.refl

Conclusion "
### 証明を振り返る
恒等写像は全単射であり、和の値も変えません。したがってどの加法構造も自分自身と加法同型です。
"
