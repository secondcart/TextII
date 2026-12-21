import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 18
Title "商集合を通る写像の全射性"

Introduction "
元の f が全射なら、商の上に降ろした写像の出力に欠けは生じるでしょうか。第15問の合成で、全射性を調べたい写像がどちら側にあるかに注目してください。
"

/-- 商集合を通る写像の全射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  Hint "第6問の定理を適用して、射影を先に行う合成の全射性に帰着します。"
  Hint (hidden := true) "入力例　`apply TextII.surjectiveOfComp (TextII.projection {s}) (TextII.descend {s} {f} {h})`"
  apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)
  Hint "合成は定義上 {f} と同じなので {hf} を使います。"
  Hint (hidden := true) "入力例　`exact {hf}`"
  exact hf

NewTheorem TextII.factorUnique

Conclusion "
### 証明を振り返る
元の写像で y の原像を一つ選ぶと、その同値類が商集合上の写像で y の原像になります。商を通しても全射性は保たれます。
"
