import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 20
Title "具体的な全単射"

Introduction "
正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

これで奇数・偶数への対応が全単射であることが示せました。
"

/-- 具体的な全単射。 -/
Statement : Function.Bijective TextII.parityMap := by
  Hint (strict := true) "単射性と全射性を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.parityInj, TextII.paritySurj⟩`"
  exact ⟨TextII.parityInj, TextII.paritySurj⟩

NewTheorem TextII.paritySurj

Conclusion "
### 紙の証明
正の番号の偶奇がビットを決め、そこから元の自然数も決まるので単射である。逆にすべての正の番号について、偶奇に合わせて原像を作れるので全射でもある。よって全単射である。
"
