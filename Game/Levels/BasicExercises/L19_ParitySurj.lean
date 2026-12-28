import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 19
Title "偶奇で原像を選んで全射性を示す"

Introduction "
どんな正の番号を指定されても、第17問と第18問のどちらかで原像を作れますか。二つの補題の仮定を見比べましょう。
"

/-- 偶奇で原像を選んで全射性を示す。 -/
Statement : Function.Surjective TextII.parityMap := by
  Hint "全射性を示すため、正の番号を一つ受け取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "2 で割った余りが 0 かどうかで場合を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases h : {y}.val % 2 = 0`"
  by_cases h : y.val % 2 = 0
  Hint "余りが 0 の枝には第17問の構成が使えます。"
  Hint (hidden := true) "入力例　`exact TextII.parityEvenPreimage {y} {h}`"
  exact TextII.parityEvenPreimage y h
  Hint "余りが 0 でない枝には第18問の構成が使えます。"
  Hint (hidden := true) "入力例　`exact TextII.parityOddPreimage {y} {h}`"
  exact TextII.parityOddPreimage y h

NewTheorem TextII.parityOddPreimage

Conclusion "
### 紙の証明
任意の正の番号について、偶数なら第17問、奇数なら第18問から原像が得られます。これで全射性が従います。ここでの `by_cases` は自然数の余りと 0 の等号を判定できるため、一般の命題に対する排中律を必要としません。
"
