import Game.Topics.Inference

World "Inference"
Level 14
Title "誤った推論：後件肯定の反例"

Introduction "
P → Q と Q から P を導く後件肯定は、一般には妥当ではありません。例えば n=6 は偶数ですが4の倍数ではありません。真理値 P=偽、Q=真 を代入して形式的に反例を示します。
"

/-- 誤った推論：後件肯定の反例。 -/
Statement : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  Hint (strict := true) "結論が真なら前提も真になるという推論が、どの P と Q にも通用すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "前提を偽、結論を真とすれば含意は成立します。結論は入力に関係なく真です。"
  Hint (hidden := true) (strict := true) "入力例　`have hpq : False → True := fun _ => True.intro`"
  have hpq : False → True := fun _ => True.intro
  Hint (strict := true) "この例では含意と結論がそろっています。仮定を使うと、偽であるはずの前提まで導けます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} False True {hpq} True.intro`"
  exact h False True hpq True.intro

Conclusion "
### 証明を振り返る
P を偽、Q を真とします。含意と Q はともに真ですが、P は偽です。結論が成り立っていても、それを導くのに十分な条件がすべて成立するとは限りません。
"
