import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 22
Title "全射性：g(b) が内側なら一つ戻れる"

Introduction "
第21問ではどの段階にいるかが分かっていました。`g b` が和集合に入ることしか分からないとき、段階の番号が 0 になる可能性はありますか。
"

/-- 全射性：g(b) が内側なら一つ戻れる。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  Hint (strict := true) "所属する段階を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.sbStarMem {f} {g} ({g} {b})).mp {hb} with ⟨n, hn⟩`"
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  Hint "0 と後続の場合に分けます。帰納法ではありません。"
  Hint (hidden := true) "入力例　`cases {n}`"
  cases n
  Hint "{g} {b} は {b} を証人として像に属するので矛盾します。"
  Hint (hidden := true) "入力例　`exact False.elim ({hn} ⟨{b}, rfl⟩)`"
  exact False.elim (hn ⟨b, rfl⟩)
  Hint "後続の場合は第21問の `TextII.sbStepBackSucc` で一段戻れます。"
  Hint (hidden := true) "入力例　`exact TextII.sbStepBackSucc {f} {g} {hg} {b} _ {hn}`"
  exact TextII.sbStepBackSucc f g hg b _ hn

NewTheorem TextII.sbStepBackSucc

Conclusion "
### 証明を振り返る
`g b` は b を原像に持つので、g の像の補集合 A₀ には入りません。所属する段階の番号は必ず後続の形になり、第21問で一つ前に戻れます。
"
