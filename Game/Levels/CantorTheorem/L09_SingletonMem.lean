import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 9
Title "一点集合に元が入ることを確かめる"

Introduction "
第8問で全射がないと分かりました。では、異なる入力を区別したまま、各元を部分集合に送れるでしょうか。

候補は `a` を一点集合 `{a}` に送る `TextII.cantorSingleton` です。まず、元を後で取り出す手がかりになる所属を示します。
"

/-- 一点集合に元が入ることを確かめる。 -/
Statement {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  Hint "`Set.mem_singleton_iff` のどちらの向きなら、元どうしの等号から所属を得られますか。"
  Hint (hidden := true) "入力例　`exact Set.mem_singleton_iff.mpr rfl`"
  exact Set.mem_singleton_iff.mpr rfl

NewDefinition TextII.cantorSingleton

Conclusion "
### 証明を振り返る
`a ∈ {a}` は `a = a` と同値です。二つの一点集合が同じだと仮定すると、この所属をもう一方へ移せます。
"
