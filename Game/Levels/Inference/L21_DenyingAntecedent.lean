import Game.Topics.Inference

World "Inference"
Level 21
Title "前件否定の反例"

Introduction "
P → Q と ¬P から ¬Q を導く前件否定は一般には誤りです。真理値表で P=偽、Q=真 の行を考えます。前提は両方真ですが結論 ¬Q は偽です。Lean では `¬ False` は `False → False` と定義上同じです。
"

/-- 前件否定の反例。 -/
Statement : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  Hint (strict := true) "前提が偽なら結論も偽と推論できると仮定します。結論だけは真となる例を探しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "前提を偽、結論を真とした含意を用意します。結論は無条件に証明できます。"
  Hint (hidden := true) (strict := true) "入力例　`have hpq : False → True := fun _ => True.intro`"
  have hpq : False → True := fun _ => True.intro
  Hint (strict := true) "前提の否定も必要です。偽の証明を受け取れば、それ自体が矛盾になります。"
  Hint (hidden := true) (strict := true) "入力例　`have hnp : ¬ False := fun hf => hf`"
  have hnp : ¬ False := fun hf => hf
  Hint (strict := true) "仮定をこの含意と前提の否定に使うと、真という命題が否定されます。真の証明を渡して矛盾を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} False True {hpq} {hnp} True.intro`"
  exact h False True hpq hnp True.intro

Conclusion "
### 紙の証明
P を偽、Q を真とします。P → Q と ¬P はともに真ですが、¬Q は偽です。前提がすべて真で結論が偽になる例があるので、この推論は一般には使えません。
"
