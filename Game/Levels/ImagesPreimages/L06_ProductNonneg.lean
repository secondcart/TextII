import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 6
Title "準備：非負の二数の積"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方の大小を示す際、差を積に分解して符号を調べます。
"

/-- 準備：非負の二数の積。 -/
Statement (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  Hint (strict := true) "非負の二数の積は非負です。mul_nonneg に二つの非負性を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact mul_nonneg {ha} {hb}`"
  exact mul_nonneg ha hb

Conclusion "
### 証明を振り返る
二つの因子がともに非負なら積も非負です。平方の差を因数分解した後は、各因子の符号から不等式を示せます。
"
