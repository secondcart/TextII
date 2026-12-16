import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 10
Title "中間集合の反例：最後は非単射"

Introduction "
合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

twoToOne は false と true をともに () に送ります。
"

/-- 中間集合の反例：最後は非単射。 -/
Statement : ¬ Function.Injective TextII.twoToOne := by
  Hint (strict := true) "単射と仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの出力が等しいことを補助命題にします。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : TextII.twoToOne false = TextII.twoToOne true := rfl`"
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  Hint (strict := true) "単射性で入力も等しくなることを導きます。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : false = true := {h} {heq}`"
  have hbad : false = true := h heq
  Hint (strict := true) "矛盾する等号から目標を閉じます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {hbad}`"
  cases hbad

NewTheorem TextII.oneToTwoNotSurjective

Conclusion "
### 証明を振り返る
二つ目の写像は false と true を同じ値に送ります。合成の途中では一方しか使わないため、この衝突は合成の単射性を妨げません。
"
