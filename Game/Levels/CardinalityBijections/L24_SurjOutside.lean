import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 24
Title "全射性：g(b) が外側の場合"

Introduction "
第23問とは逆に、`g b` が外側だとします。第16問の復元式を使うには、どの点を入力にすれば b に届くでしょうか。
"

/-- 全射性：g(b) が外側の場合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  Hint "外側の入力を復元する等式に注目しましょう。出力を {b} にするには、どの点を復元できればよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨{g} {b}, ?_⟩`"
  refine ⟨g b, ?_⟩
  Hint "{g} を適用した値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply {hg}`"
  apply hg
  Hint "目標は `{g} (TextII.sbMap {f} {g} ({g} {b})) = {g} {b}` です。外側の計算規則を使います。"
  Hint (hidden := true) "入力例　`exact TextII.sbOutside {f} {g} ({g} {b}) {hb}`"
  exact TextII.sbOutside f g (g b) hb

NewTheorem TextII.sbSurjInside

Conclusion "
### 証明を振り返る
入力に `g b` を選びます。第16問により、この入力での出力を g で送ると `g b` に戻ります。g は単射なので、出力そのものが b です。
"
