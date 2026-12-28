import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 11
Title "逆像の像で全射を特徴づける"

Introduction "
第7問では二つの一点集合を選びました。逆像の像が元に戻るという等式から全射性を読み取るとき、決め手になった集合は何でしたか。
"

/-- 逆像の像で全射を特徴づける。 -/
Statement {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  Hint "全射性を導く向きと、全射性を使う向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "全体集合への適用をまとめた第10問の定理を使います。"
  Hint (hidden := true) "入力例　`exact TextII.surjOfImagePreimage {f}`"
  exact TextII.surjOfImagePreimage f
  Hint "逆向きには、全射性と任意の終域の部分集合を受け取ります。"
  Hint (hidden := true) "入力例　`intro hf T`"
  intro hf T
  Hint "全射ならどの集合でも往復できることを第9問から得ます。"
  Hint (hidden := true) "入力例　`exact TextII.reviewImagePreimageOfSurj {f} {hf} {T}`"
  exact TextII.reviewImagePreimageOfSurj f hf T

NewTheorem TextII.surjOfImagePreimage

Conclusion "
### 紙の証明
すべての `T` で逆像の像が `T` に等しければ、第10問のように全体集合を代入して全射性が従います。逆に全射なら第9問の両方向の包含が成立します。第7問では入力を区別するために一点集合を、ここでは全出力を調べるために全体集合を使いました。

### 紙で考える課題
`f : {1, 2} → {a}` を考えます。`S = {1}`、`T = {2}` のとき、`f(S ∩ T)` と `f(S) ∩ f(T)` を計算してください。終域の任意の部分集合 `U` について `f(f⁻¹(U)) = U` は成り立ちますか。次に、単射でも全射でもない写像を一つ作り、第7問と第11問の等式がそれぞれ崩れる集合を挙げてください。
"
