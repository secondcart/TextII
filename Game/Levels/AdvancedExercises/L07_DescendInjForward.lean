import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 7
Title "商型上の単射性から同値関係を得る"

Introduction "
`f a = f b` のとき、`a` と `b` が同じ類に入ることは、商型上の単射性から分かるでしょうか。

画面の `s a b` は `s.r a b` と同じ同値関係を表します。
"

/-- 商型上の単射性から同値関係を得る。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  Hint "元の写像が同じ値を取る二元と、その値の等号を受け取ります。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "第6問の計算規則を逆に読み、`{hab}` を二つの類での値の等号として書きましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : TextII.descend {s} {f} {h} (TextII.projection {s} {a}) = TextII.descend {s} {f} {h} (TextII.projection {s} {b}) := {hab}`"
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  Hint (strict := true) "単射性 `{hf}` を `{he}` に使えば、値の等号から何の等号が得られますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hq := {hf} {he}`"
  have hq := hf he
  Hint "`Quotient.exact` で、類の等号 `{hq}` から代表元の同値性を読み取ります。"
  Hint (hidden := true) "入力例　`exact Quotient.exact {hq}`"
  exact Quotient.exact hq

NewTheorem TextII.reviewDescendMk

Conclusion "
### 証明を振り返る
同じ出力を与える二つの類は、単射性により一致します。したがって、その代表元 `a` と `b` は同値です。
"
