# 第20回　非可算集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全44問。二値列をどんな順番で並べても、表にない列を一本作れます。その列を実数の点や自然数の部分集合として読むと、何が分かるでしょうか。

第8・30・44問には、紙で考える課題があります。Lean の模範解答と紙の解答例は別々に開けます。[三進級数とその評価](series.md) には級数の補題を、[補助教材](../Test/World20Supplement.lean) には三つの課題に対応する Lean の例と公理の確認を収録しました。

## 第1問　すべて 0 の二値列

第19回では有理数を一列に並べました。今度は、0 と 1 が無限に続く列を一本の対象として扱います。

`TextII.BitSeq` は `ℕ → Bool` です。位置を 0 から数え、`false` を 0、`true` を 1 と読みます。すべて 0 の列で位置を変えてみると、何が変わるでしょうか。

```lean
example (n : ℕ) : TextII.zeroSeq n = false := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.zeroSeq` はどの添字にも `false` を返す定数関数です。添字 n が未定でも、定義を読むだけで値が決まります。

### Lean での証明

```lean
example (n : ℕ) : TextII.zeroSeq n = false := by
  rfl
```

</details>

## 第2問　交互に現れる 0 と 1

第1問の定数列とは違い、添字を一つ進めるたびに値が切り替わる列を作ります。

`TextII.alternatingSeq` は添字を 2 で割った余りが 1 かを判定します。第 0 成分と第 1 成分はどちらが 1 でしょうか。

```lean
example : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
偶数番の余りは 0、奇数番の余りは 1 です。`decide` で確かめた二つの値を順に読むと、列は 0、1、0、1、… と始まります。

### Lean での証明

```lean
example : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  constructor
  decide
  decide
```

</details>

## 第3問　二値列全体は空でない

二値列をすべて並べられると仮定する前に、第19回の列挙の定理に必要な条件をそろえます。

列全体が空でないことを示すには、何本の例があれば十分でしょうか。

```lean
example : Nonempty TextII.BitSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一本でも列を挙げれば `Nonempty TextII.BitSeq` を示せます。例えば第1問の列を使えます。第2問の列でも同じ役割を果たします。

### Lean での証明

```lean
example : Nonempty TextII.BitSeq := by
  exact ⟨TextII.zeroSeq⟩
```

</details>

## 第4問　反転した値は元と異なる

どんな値を渡されても、必ずそれとは違う値を返すにはどうすればよいでしょうか。

`!b` は真偽値 b の反転です。命題の否定 `¬ P` と違い、結果も `Bool` の値になります。

```lean
example (b : Bool) : (!b) ≠ b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`false` を反転すると `true`、`true` を反転すると `false` です。どちらでも元と異なるので、反転で変わらない値はありません。

### Lean での証明

```lean
example (b : Bool) : (!b) ≠ b := by
  cases b <;> decide
```

</details>

## 第5問　対角成分の反転

二値列を並べた表 `f : ℕ → TextII.BitSeq` を考えます。第 n 行の第 n 成分はどう書けるでしょうか。

`f n` は一本の列、`f n n` はその中の一成分です。対角線上の値を順に反転して作る新しい列を `TextII.diagonal f` と呼びます。

```lean
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
新しい列の第 n 成分は `!(f n n)` です。第4問より、この値は第 n 行の同じ位置の値と必ず異なります。ここではまだ一成分だけを比較しています。

### Lean での証明

```lean
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  change (!(f n n)) ≠ f n n
  exact TextII.flipNe (f n n)
```

</details>

## 第6問　対角線を反転した列はどの行とも異なる

第5問で見つけた一か所の食い違いから、二本の列全体が違うと言えるでしょうか。

同じ関数なら、どの入力でも出力が一致します。第13回の `congrFun` で比べる位置を指定できます。

```lean
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対角線を反転した列と第 n 行が同じなら、第 n 成分も同じです。これは第5問と矛盾します。行ごとに違いを見つける位置を変えてよいことが鍵です。

### Lean での証明

```lean
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  intro h
  have hn : TextII.diagonal f n = f n n := congrFun h n
  exact TextII.diagonalEntryNe f n hn
```

</details>

## 第7問　どの列挙も全射ではない

表の行をどんな順に並べても、第6問でどの行とも異なると示した列に行番号を付けられるでしょうか。

全射ならば、どの二値列にもそれと等しい行があるはずです。表そのものから作った列にもこの条件を使ってみましょう。

```lean
example (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全射だと仮定して、対角線を反転した列が第 n 行に現れるとします。第6問よりその行とは異なるので矛盾します。どの表からも具体的に一列を作れるため、ここまでの議論に排中律も選択公理も要りません。

### Lean での証明

```lean
example (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.diagonal f) with ⟨n, hn⟩
  exact TextII.diagonalNe f n hn.symm
```

### 途中の結果に名前を付ける別解

上の証明の `rcases` の一行を、次の二行に置き換えられます。

```lean
have hpre := hf (TextII.diagonal f)
rcases hpre with ⟨n, hn⟩
```

</details>

## 第8問　二値列全体は非可算

第7問が否定したのは自然数からの全射です。自然数への単射で定義した「可算」と、どうつながるでしょうか。

第3問でそろえた非空条件と、第19回の列挙による特徴付けを組み合わせます。

```lean
example : ¬ Countable TextII.BitSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二値列全体が可算だとします。空ではないので、自然数から二値列全体への全射が存在します。これは第7問と矛盾するため、二値列全体は非可算です。

列挙の存在を得る `TextII.countableIffEnumeration` は、番号に対応する元があるかを古典論理で判定し、存在すれば選び出す構成を使います。反転だけで列挙の漏れを示した第7問と、ここが異なります。

### Lean での証明

```lean
example : ¬ Countable TextII.BitSeq := by
  intro hc
  letI : Nonempty TextII.BitSeq := TextII.bitsNonempty
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  exact TextII.noSurjBitSeq f hf
```

### 途中の結果に名前を付ける別解

上の証明の `rcases` の一行を、次の二行に置き換えられます。

```lean
have henum := (TextII.countableIffEnumeration TextII.BitSeq).mp hc
rcases henum with ⟨f, hf⟩
```

</details>

### 紙で考える課題

四本の二値列の最初の四成分が、上から順に `0000`、`1111`、`0101`、`1010` です。行も位置も 0 から数えます。対角成分を反転した列の先頭四成分を書き、どの行とも違うことを確かめてください。

次に、ある位置から先がすべて 0 になる列だけを考えます。これらの列はなぜ可算ですか。すべてを並べた表で同じ反転をしても矛盾しない理由を説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**行ごとに、違いを一か所見つけます。**

| 行番号 n | 先頭の四成分 | 第 n 成分 | 反転後 |
| ---: | :---: | :---: | :---: |
| 0 | `0000` | 0 | 1 |
| 1 | `1111` | 1 | 0 |
| 2 | `0101` | 0 | 1 |
| 3 | `1010` | 0 | 1 |

上から対角成分を読むと `0100` です。反転すると **`1011`** になります。第 0 行とは位置 0、第 1 行とは位置 1、第 2 行とは位置 2、第 3 行とは位置 3 で異なります。どんな続きを書いても、この違いは消えません。

![四行の表で位置 0、1、2、3 を順に選び、対角成分 0100 を反転して 1011 を得る図](world20-diagonal.svg)

**途中からずっと 0 になる列に限るとどうなるでしょうか。**

位置 N 以降がすべて 0 なら、最初の N 成分で列が決まります。候補は N ごとに 2ᴺ 本です。N を 0、1、2、… と増やし、長さ N の二値の文字列を辞書順に並べて、各文字列の後ろに 0 を補います。重複はありますが、該当する列はすべてどこかに現れるので可算です。

この列挙から作った反転後の列が、もし途中からすべて 0 になれば、それも表のある行に現れるはずです。しかし、その行番号の位置で必ず食い違います。したがって反転後の列には **1 が無限回現れます**。漏れた一本は最初から列挙の対象外なので、全射性と矛盾しません。上の四行だけでは、こうした無限の尾部の性質までは決まりません。

[補助教材](../Test/World20Supplement.lean) では、長さ N の二値列に 0 を補う操作を `zeroExtend N` と書きます。N を固定したときの像は有限なので、第19回の可算和の定理を使っても可算性を示せます。紙の解答では各行に同じ辞書順を使えるため、行ごとに列挙を選ぶ必要がありません。

</details>

## 第9問　非可算性は単射の終域に伝わる

二値列を区別したまま別の型に移せたら、その型にも番号を振れないと分かるでしょうか。

第19回で、可算な型に単射で入る型は可算だと示しました。その結論が成り立たないとき、終域について何が言えますか。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
終域に重複のない番号を付けられると、単射を通じて定義域にも重複のない番号が付きます。定義域は非可算なので矛盾します。これで、以後は単射を作ることに集中できます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  intro hb
  letI : Countable β := hb
  exact ha (TextII.countableOfInj f hf)
```

</details>

## 第10問　二値列の成分を実数に変える

二値列を実数に移すとき、別の列が同じ小数を表さないようにするには、どの桁を使えばよいでしょうか。

`TextII.digit` は `false` を実数の 0、`true` を実数の 1 に変えます。三進級数ではこの値を 2 倍してから各位に置くので、三進展開の桁はそれぞれ 0 と 2 です。

ここからは解析学の先取りです。第11〜22問では、等比級数の収束や和の分解などの一般則は、`TextII.geometricConverges` など証明済みの補題として使えます。

```lean
example (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.digit b` が取り得る値は 0 と 1 だけです。この上下の評価に各位の重みを掛ければ、一つの桁が全体にどれだけ寄与するか分かります。

### Lean での証明

```lean
example (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  cases b <;> norm_num [TextII.digit]
```

</details>

## 第11問　公比 1/3 の等比級数の収束

三進小数で右へ一桁進むと、同じ桁の寄与は何倍になりますか。

まず、初項 1、公比 1/3 の等比級数を考えます。`Summable` は無限に足したときに和が存在するという条件です。

```lean
example : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
公比 1/3 は 0 以上で 1 より小さいので、等比級数は収束します。`apply` で一般則を使うと、確認すべき二つの不等式が現れます。

### Lean での証明

```lean
example : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  apply TextII.geometricConverges
  norm_num
  norm_num
```

</details>

## 第12問　重みの級数も収束する

第11問の等比級数を、最初の桁が 2 のときの寄与に合わせて調整しましょう。

第 n 成分の重みは `(2 / 3) * (1 / 3) ^ n` です。すべての項に同じ数を掛けると収束はどうなりますか。

```lean
example : Summable TextII.weight := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
初項を 2/3 に変えても、公比は 1/3 のままです。`TextII.scaleSeries` を使うと、収束の証明を定数倍した級数にも利用できます。

### Lean での証明

```lean
example : Summable TextII.weight := by
  exact TextII.scaleSeries (2 / 3) TextII.geoSummable
```

</details>

## 第13問　重みの非負性

重みを掛けて第10問の不等式を使うには、先に重みの何を確かめる必要がありますか。

`positivity` は、積やべきに現れる数の符号から式全体の符号を調べます。

```lean
example (n : ℕ) : 0 ≤ TextII.weight n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各位の重みは正の数 2/3 と、正の数 1/3 の自然数乗との積です。特に 0 以上なので、不等号の向きを変えずに両辺に掛けられます。

### Lean での証明

```lean
example (n : ℕ) : 0 ≤ TextII.weight n := by
  unfold TextII.weight
  positivity
```

</details>

## 第14問　三進級数の各項は非負

第 n 成分が全体の値を減らすことはあるでしょうか。

`TextII.bitTerm s n` は、その位置の重みと `TextII.digit (s n)` の積です。二つの因子の下界を別々に探してください。

```lean
example (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第13問より重みは非負です。第10問より桁を表す実数も非負です。したがって積である第 n 項は非負です。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  apply mul_nonneg
  exact TextII.weightNonneg n
  exact (TextII.digitBounds (s n)).1
```

</details>

## 第15問　三進級数の各項は重み以下

一つの項が、その位置に割り当てた重みを超えないことをどう示しますか。

第14問では桁の下界を使いました。今回はもう一方の不等式に、どんな数を掛けられるでしょうか。

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
桁を表す実数は 1 以下です。非負の重みを両辺に掛けると、第 n 項は重みと 1 の積以下です。右辺を整理すれば求める評価になります。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  have hd := (TextII.digitBounds (s n)).2
  have hw := TextII.weightNonneg n
  have h := mul_le_mul_of_nonneg_left hd hw
  rw [mul_one] at h
  exact h
```

</details>

## 第16問　比較判定法で三進級数の収束を示す

列によって 0 が現れる位置は違います。どんな二値列でも、各項を足し続けて和が定まるでしょうか。

第12問で扱った級数と、各項の大きさを比べてください。

```lean
example (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各項は 0 以上で、同じ位置の重み以下です。重みの級数は収束するので、比較判定法により三進級数も収束します。

### Lean での証明

```lean
example (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  apply TextII.compareSeries TextII.weightSummable
  exact TextII.termNonneg s
  exact TextII.termLe s
```

</details>

## 第17問　重みの無限和は 1

すべての位置で重みを使い切ったとき、総和はどれだけになりますか。

`∑'` は無限和を表します。第12問で収束が分かった重みの級数に、初項と公比から和を求める公式を使います。

```lean
example : (∑' n : ℕ, TextII.weight n) = 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
初項を「1 から公比を引いた数」で割ると、`(2 / 3) / (1 - 1 / 3) = 1` です。すべての成分が `true` の列なら、この値を実際に取ります。

### Lean での証明

```lean
example : (∑' n : ℕ, TextII.weight n) = 1 := by
  unfold TextII.weight
  rw [TextII.geometricTotal (2 / 3) (r := 1 / 3) (by norm_num) (by norm_num)]
  norm_num
```

</details>

## 第18問　三進級数の値は 0 以上 1 以下

第16問の収束に加えて、三進級数の値がどの区間に入るかまで言えるでしょうか。

`TextII.ternary s` は列 s の各項を足した実数です。第14・15問の評価と第17問の総和をつなげましょう。

```lean
example (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各項が非負なので和も非負です。さらに各項が重み以下なので、どちらの級数も収束することから、三進級数の値は重みの総和 1 以下です。

### Lean での証明

```lean
example (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  apply TextII.boundSeries (TextII.termSummable s) TextII.weightSummable TextII.weightSum
  exact TextII.termNonneg s
  exact TextII.termLe s
```

</details>

## 第19問　尾部の第 n 成分

三進級数の値から、先頭の成分を外した残りの情報を取り出したいと思います。

この残りの列を「尾部」と呼び、`TextII.tailSeq s` と書きます。尾部の第 0 成分は、元の列の何番目の成分でしょうか。

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
尾部では元の第 1 成分が第 0 成分に移ります。一般に尾部の第 n 成分は元の第 (n + 1) 成分です。この添字のずれを、次は重みに反映します。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  rfl
```

</details>

## 第20問　添字を一つずらした項

元の列と尾部で、同じ成分の重みを比べるとどちらが大きいでしょうか。

第19問で対応させた二つの位置では、重みのべきの指数が一つ違います。

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
元の列では尾部よりも右に一桁あるため、元の項は尾部の対応する項の 1/3 倍です。`pow_succ` が、この一桁分を積の形で取り出します。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  ring
```

</details>

## 第21問　尾部の級数の和

第20問で現れた係数を、無限和の外に出してよいでしょうか。

第 1 項以降を足す和と、尾部を第 0 項から足す和を比べます。どの列の収束が使えますか。

```lean
example (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第16問の収束は尾部にも使えます。各項が同じ比で対応するので、元の第 1 項以降の和は尾部の三進級数の値の 1/3 倍です。

### Lean での証明

```lean
example (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  apply TextII.scaleTotal (TextII.termSummable (TextII.tailSeq s))
  exact TextII.termShift s
```

</details>

## 第22問　三進級数を先頭と尾部に分解する

先頭の一項を取り出すと、三進級数の値はどんな二つの量に分かれますか。

先頭の寄与は `s 0` だけで決まります。残りの和は第21問の形にそろえてください。

```lean
example (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
先頭が `false` なら最初の寄与は 0、`true` なら 2/3 です。どちらの場合も残りは尾部の値の 1/3 倍です。この分解式を使って、先頭を実数値から読み取ります。

### Lean での証明

```lean
example (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  unfold TextII.ternary
  rw [TextII.firstTerm (TextII.termSummable s)]
  rw [TextII.tailSum s]
  simp [TextII.bitTerm, TextII.weight, TextII.ternary]
```

</details>

## 第23問　先頭が false なら三進級数の値は 1/3 以下

最初の三進の桁が 0 のとき、残りの桁をどれだけ大きくしても越えられない境界はどこでしょうか。

`TextII.codingZeroPrefix` は第22問の分解式を `s 0 = false` の場合に使いやすくした補題です。

```lean
example (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭の寄与は 0 です。第18問より尾部の値は高々 1 なので、その 1/3 倍は高々 1/3 です。残りがすべて `true` なら上端に届きます。

### Lean での証明

```lean
example (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  rw [TextII.codingZeroPrefix s h]
  apply TextII.codingLowerThird
  exact (TextII.ternaryBounds (TextII.tailSeq s)).2
```

</details>

## 第24問　先頭が true なら三進級数の値は 2/3 以上

第23問とは逆に、先頭が `true` なら、残りがどんな列でもどこまでの値が保証されますか。

三進展開での最初の桁は 2 です。`TextII.codingOnePrefix` でその寄与を取り出せます。

```lean
example (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭だけで 2/3 を得ます。第18問より尾部の値は非負なので、その 1/3 倍を足しても 2/3 を下回りません。残りがすべて `false` なら下端に届きます。

### Lean での証明

```lean
example (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  rw [TextII.codingOnePrefix s h]
  apply TextII.codingUpperThird
  exact (TextII.ternaryBounds (TextII.tailSeq s)).1
```

</details>

## 第25問　異なる先頭なら三進級数の値も異なる

二進小数では、最初の桁の違いを残りの桁で埋められる場合があります。桁を 0 と 2 に限った三進展開でも同じことが起きますか。

第23・24問で得た二つの区間の端を比べてみましょう。

```lean
example (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一方が高々 1/3、他方が少なくとも 2/3 です。間には幅 1/3 の隔たりがあり、端点でも重なりません。したがって二列の値は異なります。

### Lean での証明

```lean
example (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  intro h
  have h₁ := TextII.headZeroUpper a ha
  have h₂ := TextII.headOneLower b hb
  linarith
```

</details>

## 第26問　値が等しければ先頭が等しい

三進級数の値が等しい二列について、まずどの位置の一致を読み取れますか。

先頭の組合せは四つです。第25問にそのまま当てはまる場合と、二列を入れ替えて使う場合があります。

```lean
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭が違う二通りの場合には、第25問から値も違うことになり、仮定と矛盾します。残る二通りでは先頭が一致します。ここで調べたのは `Bool` の二つの値です。

### Lean での証明

```lean
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  cases ha : a 0 <;> cases hb : b 0
  rfl
  exact False.elim (TextII.headMixed a b ha hb h)
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  rfl
```

</details>

## 第27問　値の一致は尾部でも維持される

先頭が同じだと分かったら、二つの尾部についても三進級数の値を比較できるでしょうか。

第22問の分解式を等号の両側に使うと、第26問の結果でどの項をそろえられますか。

```lean
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
共通の先頭の寄与を引くと、二つの尾部の値をそれぞれ 1/3 倍したものが等しくなります。両辺を 3 倍すれば尾部の値も一致します。

### Lean での証明

```lean
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  have hh := TextII.headEq a b h
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  exact TextII.codingCancelPrefix _ _ _ h
```

</details>

## 第28問　成分一致の帰納段階

値の等しい任意の二列で第 n 成分が一致すると分かっているとします。この事実をどの二列に使えば、一つ先の成分を比べられますか。

第19問の添字の対応と第27問の等式を組み合わせます。

```lean
example (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
尾部どうしも値が等しいので、帰納法の仮定を二つの尾部に適用できます。そこで一致した第 n 成分は、元の二列の第 (n + 1) 成分です。

### Lean での証明

```lean
example (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  intro a b h
  have ht := TextII.tailEq a b h
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht
```

</details>

## 第29問　数学的帰納法で全成分の一致を得る

第26問の先頭の一致と第28問の一段進める議論を、すべての位置に広げましょう。

成分番号 n について帰納します。途中で尾部に取り替えられるように、二列は結論の中で「任意」としておくのが要点です。

```lean
example (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第 0 成分の一致は第26問で示しました。任意の二列について第 n 成分の一致が分かれば、第28問から第 (n + 1) 成分も一致します。数学的帰納法により、すべての位置で一致します。

### Lean での証明

```lean
example (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  revert n
  apply TextII.natInduction
  exact TextII.headEq
  exact TextII.digitEqStep
```

</details>

## 第30問　三進級数による写像は単射

第29問で一つずつ確かめた成分の等号を、二列そのものの等号にまとめるにはどの道具を使いますか。

第6問で列の等号から一成分の等号を取り出した操作と、向きを比べてください。

```lean
example : Function.Injective TextII.ternary := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
等しい実数値から任意の位置の成分が一致すると分かります。二値列は自然数からの関数なので、関数の外延性により二列は等しくなります。これで三進級数による写像の単射性が示せました。

### Lean での証明

```lean
example : Function.Injective TextII.ternary := by
  intro a b h
  funext n
  exact TextII.digitEq n a b h
```

</details>

### 紙で考える課題

先頭が 1 の二値列 1, 0, 1, 0, … を三進級数に送り、等比級数の和を求めてください。次に二進小数の 0.1000… と 0.0111… を比べましょう。二進展開では単射にならない理由と、三進展開で 0 と 2 だけを使う効果を説明できますか。

<details>
<summary>紙の課題の解答例を開く</summary>

**二値列の 1 は、三進展開の桁 2 に対応します。**

位置 0、2、4、… の重みを足します。三進小数では 0.202020… です。二桁ごとに次の項が現れるので、公比は 1/9 です。

$$
T= \frac{2}{3}+\frac{2}{27}+\frac{2}{243}+\cdots
  =\frac{2/3}{1-1/9}=\frac{3}{4}.
$$

二桁を取り除くと元の列に戻るので、第22問を二度使っても $T=2/3+T/9$ が得られます。

**二進小数では、先頭の違いが残りでちょうど埋まります。**

$$
(0.1000\ldots)_2=\frac12,\qquad
(0.0111\ldots)_2=\frac14+\frac18+\cdots=\frac{1/4}{1-1/2}=\frac12.
$$

別の二値列が同じ値を取るので、この方法では単射になりません。

![二進小数の二区間が 1/2 で接するのに対し、三進展開の桁を 0 と 2 に限ると 1/3 と 2/3 の間が空く図](world20-intervals.svg)

三進展開では、最初の桁が 0 なら残りをすべて 2 にしても 1/3 までです。最初の桁が 2 なら残りをすべて 0 にしても 2/3 です。二列がもっと後ろで初めて違う場合も、共通の先頭を取り除くたびに値の等号は保たれるので、その位置で同じ議論ができます。

</details>

## 第31問　実数は非可算

二値列から実数への単射が手に入りました。第8問の非可算性をどこまで移せるでしょうか。

第9問の定理に必要なのは単射です。すべての実数をこの方法で表せることは要求されません。

```lean
example : ¬ Countable ℝ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二値列全体は非可算で、三進級数により実数全体へ単射で移せます。もし実数に重複のない番号が振れたら、同じ番号で二値列を区別できてしまいます。したがって実数は非可算です。

### Lean での証明

```lean
example : ¬ Countable ℝ := by
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable
```

</details>

## 第32問　閉区間への写像も単射

第18問の評価を使い、三進級数の終域を閉区間 `[0, 1]` に絞ります。元の単射性をそのまま使えるでしょうか。

`TextII.ternaryInterval s` は、実数値に区間内にあることの証明を添えた部分型の元です。

```lean
example : Function.Injective TextII.ternaryInterval := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
閉区間の元として等しければ、`Subtype.val` で取り出した実数値も等しくなります。第30問の単射性を適用すれば、入力の二列は等しくなります。

### Lean での証明

```lean
example : Function.Injective TextII.ternaryInterval := by
  intro a b h
  have heq : TextII.ternary a = TextII.ternary b := congrArg Subtype.val h
  exact TextII.ternaryInj heq
```

</details>

## 第33問　閉区間 [0,1] は非可算

実数全体から長さ 1 の閉区間だけを切り取ると、点を列挙できるようになるでしょうか。

第31問で使った単射を第32問の単射に取り替えると、同じ議論をどの型に使えますか。

```lean
example : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二値列全体から閉区間への単射があるので、区間に番号が振れれば二値列にも番号が振れます。これは第8問に反するので、閉区間 `[0, 1]` も非可算です。

### Lean での証明

```lean
example : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable
```

</details>

## 第34問　自然数から実数への単射

自然数を実数として読み直しても、異なる自然数は区別できるでしょうか。第19回第44問で有理数に移したときと同じ方法を試しましょう。

型変換の前後で等号を移す `exact_mod_cast` が使えます。

```lean
example : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの自然数が実数として一致すれば、型変換の前の自然数も一致します。この単射が、次の濃度の比較で小さい側から大きい側への向きを与えます。

### Lean での証明

```lean
example : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  intro a b h
  change (a : ℝ) = (b : ℝ) at h
  exact_mod_cast h
```

</details>

## 第35問　自然数の濃度は実数の濃度より真に小さい

第34問の単射だけで、濃度が真に小さいと結論できるでしょうか。

第18回の `TextII.SizeLT` の二条件のうち、全単射の存在を否定するために第31問をどう使いますか。

```lean
example : TextII.SizeLT ℕ ℝ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数から実数へは単射があります。仮に全単射もあれば、その逆写像で実数に自然数の番号を振れてしまいます。第31問と矛盾するので、自然数の濃度は実数の濃度より真に小さいと分かります。

### Lean での証明

```lean
example : TextII.SizeLT ℕ ℝ := by
  constructor
  exact TextII.sizeLEOfInj (Nat.cast : ℕ → ℝ) TextII.natRealInj
  intro h
  rcases h with ⟨e⟩
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)
```

</details>

## 第36問　実数内の有理数全体は可算

実数直線のうち、有理数で表せる点だけに絞るとどうでしょうか。

第19回で扱った型 `ℚ` と、実数の部分集合 `TextII.rationalReals` を結ぶ写像の像を考えます。

```lean
example : TextII.rationalReals.Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有理数は可算です。実数への型変換で得られる値域も、可算な型からの写像の像なので可算です。稠密であることは可算性と両立します。

### Lean での証明

```lean
example : TextII.rationalReals.Countable := by
  letI : Countable ℚ := TextII.rationalsCountable
  apply TextII.countableRange
```

</details>

## 第37問　有理数と無理数の和集合は実数全体

有理数で表せる点と残りの点を合わせると、実数直線上に漏れはあるでしょうか。

`TextII.irrationalReals` は実数全体から有理数を除いた集合です。ある一点の所属を考えると、どの命題で場合分けすればよいでしょうか。

```lean
example : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
実数 x を一つ取ります。x が有理数なら左の集合に属し、有理数でなければ右の集合に属します。逆にどちらに属しても実数です。したがって和集合は実数全体です。`by_cases` で有理数かどうかに排中律を使いました。

### Lean での証明

```lean
example : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  ext x
  simp only [TextII.irrationalReals, Set.mem_union, Set.mem_sdiff, Set.mem_univ]
  by_cases h : x ∈ TextII.rationalReals
  simp [h]
  simp [h]
```

</details>

## 第38問　無理数は非可算

第36問で実数の一部分は可算だと分かりました。残りの無理数まで可算だったら、どんな矛盾が起きるでしょうか。

第37問の集合の等式を、二つの可算集合の和集合に関する定理と組み合わせます。

```lean
example : ¬ TextII.irrationalReals.Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
無理数が可算だとすると、有理数との和集合も可算です。ところがこの和集合は実数全体であり、第31問の非可算性と矛盾します。したがって無理数は非可算です。

### Lean での証明

```lean
example : ¬ TextII.irrationalReals.Countable := by
  intro h
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  rw [TextII.rationalIrrationalUnion] at hu
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)
```

</details>

## 第39問　1 の位置を部分集合にする

一本の二値列を見て、1 のある位置だけメモしたら、どんな集合ができますか。

`TextII.bitsToSet s` を自然数の部分集合と見て、位置 n がメモに載る条件を読み取ります。

```lean
example (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`n ∈ TextII.bitsToSet s` は `s n = true` を表します。例えばすべて 0 の列は空集合に、すべて 1 の列は自然数全体に対応します。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  rfl
```

</details>

## 第40問　列を集合に変換して復元する

第39問でメモした集合から、元の列を復元できるでしょうか。

`TextII.setToBits S` は位置 n で `n ∈ S` を判定し、真なら `true` を返します。元の成分が 0 のところも戻るか確かめましょう。

```lean
example (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
元の成分が `true` なら位置が記録され、`false` なら記録されません。どの位置でも判定は元の値を返します。任意の集合について所属を判定する `TextII.setToBits` には古典論理を使っています。

### Lean での証明

```lean
example (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  funext n
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]
```

</details>

## 第41問　集合を列に変換して復元する

今度は任意の部分集合から出発します。列に直してから位置を集めると、元の集合が戻るでしょうか。

第40問では関数の等号でした。集合の等号なら、何を一つずつ比べればよいですか。

```lean
example (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
列の第 n 成分が `true` になるのは、ちょうど n が元の集合に属するときです。復元した集合への所属条件が元と一致するので、集合の外延性から両者は等しくなります。

### Lean での証明

```lean
example (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  ext n
  simp [TextII.bitsToSet, TextII.setToBits]
```

</details>

## 第42問　二値列全体と自然数の冪集合の濃度は等しい

第40・41問で両方向の往復が元に戻ると分かりました。これは濃度について何を意味しますか。

`Set ℕ` の元は自然数の部分集合です。二つの写像と往復の証明が `TextII.bitsSetEquiv` にまとまっています。

```lean
example : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二値列と自然数の部分集合を互いに復元できるので、両者の間には全単射があります。したがって二値列全体と自然数の冪集合の濃度は等しくなります。

### Lean での証明

```lean
example : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  exact ⟨TextII.bitsSetEquiv⟩
```

</details>

## 第43問　対角線論法を集合の言葉で表す

第5問の表の各行を、今度は自然数の部分集合と読みましょう。第 n 行の第 n 成分を反転する操作は、どんな所属条件に変わりますか。

行番号 n 自身が、その行の集合に入っているかどうかに注目します。

```lean
example (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対角線を反転した列の集合には、第 n 行の集合に n が入っていないとき、かつそのときに限って n が入ります。この集合はどの行の集合とも、その行番号の所属で食い違います。

### Lean での証明

```lean
example (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  ext n
  change (!(f n n)) = true ↔ ¬ f n n = true
  cases f n n <;> decide
```

</details>

## 第44問　総仕上げ：自然数の冪集合は非可算

自然数の部分集合をすべて一列に並べることはできるでしょうか。

第43問のように集合の言葉で対角線を考える方法もあります。ここでは第42問の対応を使って、第8問の結果を直接移してみましょう。

```lean
example : ¬ Countable (Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二値列から自然数の冪集合への全単射は特に単射です。第9問によって二値列の非可算性が移るので、冪集合は非可算です。各部分集合の中で元に番号を振れても、部分集合全体には重複なく番号を振れません。

### Lean での証明

```lean
example : ¬ Countable (Set ℕ) := by
  exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable
```

### 第20回のまとめ

#### どの表からも一本が漏れる
第 n 行の第 n 成分を反転して並べると、どの行を指されても、その行番号と同じ位置で違いを示せます。二値列全体を漏れなく並べることはできません。

#### 先頭の違いが消えない理由
二進小数の 0.1000… と 0.0111… は同じ値です。三進展開で 0 と 2 だけを使うと、先頭の桁によって値は `[0, 1/3]` と `[2/3, 1]` に分かれます。値が等しければ先頭が一致し、それを取り除いても尾部の値は一致します。成分番号についての帰納法で単射性を示しました。

#### 実数と無理数
二値列全体から閉区間 `[0, 1]` へ単射があるので、この区間も実数全体も非可算です。有理数は可算ですから、残る無理数まで可算なら実数全体も可算になってしまいます。

#### 二値列と冪集合
1 の位置を集めると自然数の部分集合になり、所属を調べれば元の列が戻ります。したがって自然数の冪集合も非可算です。反転した対角列は、自分の番号を含まない行の番号を集めた集合に対応します。

#### 排中律と古典的選択
第7問の反転による証明には排中律も選択公理も要りません。第8問では可算性から列挙を得る第19回の定理を使い、その Lean での証明は `Classical.choice` に依存します。第37問の `by_cases` では排中律を使い、第40問で導入した `TextII.setToBits` では任意の集合への所属を古典論理で判定しました。これは今回の実装で使った原理の記録です。

二本の列を一本にまとめ、平面と直線の濃度を比べる話は[第29回「発展演習：可算性と濃度」](world29.md) に続きます。第28回は数の構成と同型も復習する別のコースです。

</details>

### 紙で考える課題

自然数 n を一点集合に送る写像が単射であることを示してください。次に第35問と同じ考え方で、今回得た非可算性を使い `TextII.SizeLT ℕ (Set ℕ)` の二条件を確かめましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**自然数から冪集合への単射を作ります。**

自然数 n を一点集合 `{n}` に送ります。`{m} = {n}` なら、左辺の元 m は右辺にも入ります。一点集合 `{n}` の元は n だけなので m = n です。これで `TextII.SizeLE ℕ (Set ℕ)` が得られます。

**同じ濃度だと仮定します。**

`TextII.SameSize ℕ (Set ℕ)` なら全単射 `e : ℕ ≃ Set ℕ` があります。逆向きの `e.symm` は部分集合ごとに異なる自然数を割り当てるので、冪集合は可算になります。これは第44問の結論に矛盾します。

二条件を合わせると `TextII.SizeLT ℕ (Set ℕ)` です。第35問と同じく、一方向の単射を具体的に作り、全単射の存在を大きい側の非可算性から否定しました。

</details>
