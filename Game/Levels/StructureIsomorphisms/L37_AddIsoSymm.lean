import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 37
Title "加法同型関係の対称性"

Introduction "
加法を保つ全単射が存在することを二つの型の間の関係とみます。恒等写像、逆写像、合成写像のどれが必要か考えます。

ここで示すのは `TextII.AddIsoExists β α` です。
"

/-- 加法同型関係の対称性。 -/
Statement {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  Hint (strict := true) "加法同型を一つ取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "目標は `TextII.AddIsoExists {β} {α}` です。逆写像も加法同型です。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{e}.symm⟩`"
  exact ⟨e.symm⟩

NewTheorem TextII.addIsoRefl

Conclusion "
### 証明を振り返る
加法同型を逆向きに使っても和が保たれます。よって一方向に加法同型が存在すれば、逆方向にも存在します。
"
