import Game.Topics.Inference

World "Inference"
Level 14
Title "誤った推論：後件肯定の反例"

Introduction "
P → Q と Q から P を導く後件肯定は、一般には妥当ではありません。例えば n=6 は偶数ですが4の倍数ではありません。真理値 P=偽、Q=真 を代入して形式的に反例を示します。
"

/-- 誤った推論：後件肯定の反例。表示された命題を証明してください。 -/
Statement : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  Hint "後件肯定がすべての命題で成り立つと仮定します。。"
  Hint (hidden := true) "後件肯定がすべての命題で成り立つと仮定します。`intro h`。"
  intro h
  Hint (strict := true) "False → True の証明を作ります。。 は受け取った仮定を使わずに証明を返します。"
  Hint (hidden := true) "False → True の証明を作ります。`have hpq : False → True := fun _ => True.intro`。`fun _ =>` は受け取った仮定を使わずに証明を返します。"
  have hpq : False → True := fun _ => True.intro
  Hint "P=False、Q=True を代入し、二つの前提を与えます。。"
  Hint (hidden := true) "P=False、Q=True を代入し、二つの前提を与えます。`exact {h} False True {hpq} True.intro`。"
  exact h False True hpq True.intro

Conclusion "
False → True と True はともに成立しているのに、結論 False は成立しません。元の命題が真でも逆が真とは限らないことと同じ構造です。
"
