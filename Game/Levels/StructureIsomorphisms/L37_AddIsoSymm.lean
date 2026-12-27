import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 37
Title "加法同型関係の対称性"

Introduction "
第36問の関係で、二つの型の順を入れ替えても同型の存在が言えるでしょうか。第23問で示した逆写像の性質を思い出しましょう。
"

/-- 加法同型関係の対称性。 -/
Statement {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  Hint "存在の証明から加法同型を一つ取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "加法同型の `.symm` を使うと、矢印はどちらを向きますか。"
  Hint (hidden := true) "入力例　`exact ⟨{e}.symm⟩`"
  exact ⟨e.symm⟩

NewTheorem TextII.addIsoRefl

Conclusion "
### 証明を振り返る
加法同型の逆写像も加法同型です。逆向きの同型を一つ与えられたので、関係の対称性が従います。
"
