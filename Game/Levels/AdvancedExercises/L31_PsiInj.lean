import Game.Doc.Support
import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 31
Title "有理数との比較列は実数を区別する"

Introduction "
第30問では小さい実数を先に置きました。大小がまだ分からない二つの実数にも使えるでしょうか。
"

/-- 有理数との比較列は実数を区別する。 -/
Statement : Function.Injective TextII.psi := by
  Hint "二つの実数と、比較列が等しいという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro x y h`"
  intro x y h
  Hint (strict := true) "`lt_trichotomy` で二つの実数の大小と等号の三通りに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases lt_trichotomy {x} {y} with hlt | heq | hgt`"
  rcases lt_trichotomy x y with hlt | heq | hgt
  Hint "`{hlt}` から第30問が与える不一致は、`{h}` と両立しますか。"
  Hint (hidden := true) "入力例　`exact False.elim (TextII.psiNeOfLt {hlt} {h})`"
  exact False.elim (TextII.psiNeOfLt hlt h)
  Hint "等しい場合は、その等式をそのまま使います。"
  Hint (hidden := true) "入力例　`exact {heq}`"
  exact heq
  Hint "`{hgt}` の向きに合わせて、`{h}` の左右を入れ替えましょう。"
  Hint (hidden := true) "入力例　`exact False.elim (TextII.psiNeOfLt {hgt} {h}.symm)`"
  exact False.elim (TextII.psiNeOfLt hgt h.symm)

NewTheorem TextII.psiNeOfLt lt_trichotomy

Conclusion "
### 証明を振り返る
大小に差があれば第30問で列を区別できるので、列が同じなら二つの実数は等しくなります。ここでは実数の順序の三分律を使いました。間の有理数は、違いを示すのに一つ見つかれば十分です。

### 紙で考える課題
紙の上で、`0, 1, −1, 1/2, 2/5, 1/3` から始まる有理数の列挙を使います。`1/3` と `1/2` の比較列を最初の 6 項まで書き、初めて違う位置を求めてください。一般に `x < y` のとき、どの有理数でビットが異なるでしょうか。両端も調べてください。
"
