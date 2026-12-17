import Game.Topics.Connectives

World "Connectives"
Level 5
Title "両方真でも選言は真"

Introduction "
6 は偶数で、しかも 3 の倍数です。`Even n` はある整数 `k` について `n = k + k` と書けること、`3 ∣ n` はある整数 `k` について `n = 3 * k` と書けることです。

ゴールには `Even (6 : ℤ)` が二度現れます。第1回第4問の `have` で証明に名前を付けておくと、同じ計算を繰り返さずに済みます。存在を示すときは、`⟨証人, by タクティク⟩` の形で証人と条件の証明を一緒に渡せます。
"

/-- 両方真でも選言は真。 -/
Statement : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  Hint (strict := true) "6 はどの整数を二つ足した数ですか。後でも使うので、偶数であることの証明に名前を付けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : Even (6 : ℤ) := ⟨3, by norm_num⟩`"
  have he : Even (6 : ℤ) := ⟨3, by norm_num⟩
  Hint "外側の連言を分けると、最初のゴールは 6 の偶数性です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "6 が偶数だという証明は `{he}` として保存してあります。そのまま使いましょう。"
  Hint (hidden := true) "入力例　`exact {he}`"
  exact he
  Hint "3 の倍数であることと、最後の選言を別々に証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "6 を 3 と整数の積で表します。3 に掛ける数を商として指定しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨2, ?_⟩`"
  refine ⟨2, ?_⟩
  Hint "3 と選んだ商を掛けて 6 になることを確かめます。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num
  Hint "選言の左側を選ぶと、最初に保存した証明をもう一度使えます。"
  Hint (hidden := true) "入力例　`left`"
  left
  -- 第3手と共通のヒント（変数名はゴールに合わせて表示）
  exact he

Conclusion "
### 証明を振り返る
`6 = 3 + 3` なので 6 は偶数です。`6 = 3 * 2` なので 3 の倍数でもあります。両方の条件が成り立つこの場合も、数学の「または」は真です。

最初に偶数性の証明に `he` と名前を付けました。一度目の `exact he` は外側の連言の左を、二度目の `exact he` は最後の選言で選んだ左側を証明しています。
"
