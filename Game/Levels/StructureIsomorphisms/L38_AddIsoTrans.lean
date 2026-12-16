import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 38
Title "加法同型関係の推移性"

Introduction "
加法を保つ全単射が存在することを二つの型の間の関係とみます。恒等写像、逆写像、合成写像のどれが必要か考えます。

ここで示すのは `TextII.AddIsoExists α γ` です。
"

/-- 加法同型関係の推移性。 -/
Statement {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  Hint (strict := true) "第一の加法同型を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h₁} with ⟨e⟩`"
  rcases h₁ with ⟨e⟩
  Hint (strict := true) "第二の加法同型を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h₂} with ⟨f⟩`"
  rcases h₂ with ⟨f⟩
  Hint (strict := true) "eを先に、fを後に適用する合成です。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{e}.trans {f}⟩`"
  exact ⟨e.trans f⟩

NewTheorem TextII.addIsoSymm

Conclusion "
### 証明を振り返る
二つの加法同型を順に使うと、双方の段階で和が保たれます。合成も全単射なので、両端の構造は加法同型になります。
"
