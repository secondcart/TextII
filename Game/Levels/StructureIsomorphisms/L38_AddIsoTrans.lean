import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 38
Title "加法同型関係の推移性"

Introduction "
第37問では矢印を逆にしました。では、`α` から `β`、`β` から `γ` への加法同型をつなぐとどうなりますか。
"

/-- 加法同型関係の推移性。 -/
Statement {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  Hint "まず `α` から `β` への加法同型を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h₁} with ⟨e⟩`"
  rcases h₁ with ⟨e⟩
  Hint "次に `β` から `γ` への加法同型を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h₂} with ⟨f⟩`"
  rcases h₂ with ⟨f⟩
  Hint "`.trans` で中間の型を通る合成を作りましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{e}.trans {f}⟩`"
  exact ⟨e.trans f⟩

NewTheorem TextII.addIsoSymm

Conclusion "
### 証明を振り返る
`e.trans f` は先に `e`、次に `f` を使う加法同型です。これで推移性も得られ、第36〜38問から加法同型が存在するという関係は同値関係になります。
"
