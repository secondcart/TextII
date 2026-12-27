# 第27回　構造として数学を見る

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

整数全体と偶数全体を 1 対 1 に対応させるとき、足し算と掛け算はどちらも元のままできるでしょうか。全39問で「何を保つか」を変えながら、同型を作る方法と、どんな対応でも同型にならないことを示す方法を学びます。

| 問題 | 注目するもの | 調べること |
| --- | --- | --- |
| 第1〜8問 | 整数を 1 だけ移す全単射 | 和と大小関係の変化 |
| 第9〜16問 | 同じ二元に入れた二つの順序 | 順序の保存・反映と全順序性 |
| 第17〜30問 | 整数全体と偶数全体 | 加法同型と乗法の単位元 |
| 第31〜35問 | 正の自然数全体と整数全体 | 最小元と順序同型 |
| 第36〜39問 | 加法同型の存在 | 反射性・対称性・推移性 |

第8・16・30・35問には紙の課題があります。解答例は各問の模範解答と別に開けます。[補足教材](../Test/World27Supplement.lean) で、課題の議論も Lean で確かめられます。

通常の Lean で以下の証明を試すときは、最初に次の二行を置きます。

```lean
import Game.Topics.StructureIsomorphisms
open Set
```

## 第1問　1 だけ移す写像の左逆

整数を数直線上で右へ 1 だけ動かします。元の位置を取り戻すには、次にどちらへ動かせばよいでしょうか。

`f n = n + 1`、`g n = n - 1` とすると、左逆の条件は `g (f n) = n` です。

```lean
example (n : ℤ) : (n + 1) - 1 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先に 1 を足し、次に 1 を引くと、どの整数から出発しても元に戻ります。これで `g` が `f` の左逆だと分かります。

### Lean での証明

```lean
example (n : ℤ) : (n + 1) - 1 = n := by
  omega
```

</details>

## 第2問　1 だけ移す写像の右逆

第1問と逆の順に動かしても元に戻るでしょうか。任意の出力 `n` から、それを与える入力までさかのぼってみましょう。

```lean
example (n : ℤ) : (n - 1) + 1 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`f (g n) = n` なので `g` は右逆でもあります。任意の整数 `n` に対して `n - 1` が原像になります。

### Lean での証明

```lean
example (n : ℤ) : (n - 1) + 1 = n := by
  omega
```

</details>

## 第3問　全単射の情報を取り出す

左逆と右逆がそろうと、元の写像について何が分かりましたか。

`TextII.shiftEquiv : ℤ ≃ ℤ` は第1・2問の写像と逆写像、二つの合成の等式をまとめたものです。

```lean
example : Function.Bijective TextII.shiftEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
左逆を作用させれば入力の一致が分かり、右逆を使えば原像が見つかります。`≃` のデータから、どちらの証明も取り出せます。

### Lean での証明

```lean
example : Function.Bijective TextII.shiftEquiv := by
  constructor
  exact TextII.shiftEquiv.injective
  exact TextII.shiftEquiv.surjective
```

</details>

## 第4問　逆写像との合成

第1・2問の計算は、全単射 `e` とその逆 `e.symm` を使うとどう書けるでしょうか。

二つの合成のうち、どちらが入力側の恒等写像に当たるかも確かめましょう。

```lean
example (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`e.symm (e n)` は入力を、`e (e.symm n)` は出力を取り戻します。定義域と終域が違うときも、この順で読めます。

### Lean での証明

```lean
example (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  constructor
  exact TextII.shiftEquiv.symm_apply_apply n
  exact TextII.shiftEquiv.apply_symm_apply n
```

</details>

## 第5問　全単射でも加法を保たない

第3問の全単射で、二数の和を移した結果と、二数を別々に移して足した結果は一致するでしょうか。

`TextII.PreservesAdd f` は、この等式がすべての入力の組で成り立つという条件です。

```lean
example : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
例えば二数をともに 0 とします。和を移すと 1 ですが、別々に移して足すと 2 です。この全単射は加法を保ちません。

ここで調べたのは一つの写像です。整数から整数への別の写像、例えば恒等写像は加法を保ちます。

### Lean での証明

```lean
example : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  intro h
  have h0 := h 0 0
  change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0
  norm_num at h0
```

</details>

## 第6問　同じ全単射は順序を保つ

加法を保たなかった第5問の写像は、二数の大小関係も変えてしまうでしょうか。

`Monotone f` は `x ≤ y` なら `f x ≤ f y` という条件です。

```lean
example : Monotone TextII.shiftEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
すべての点を同じだけ動かすので、左右の順は保たれます。このように元の比較から像の比較が従うことを、順序の保存といいます。

### Lean での証明

```lean
example : Monotone TextII.shiftEquiv := by
  intro x y hxy
  change x + 1 ≤ y + 1
  omega
```

</details>

## 第7問　順序の保存と反映

移した後の位置だけを見て、元の二数の大小を復元できるでしょうか。

`f x ≤ f y` から `x ≤ y` が従うことを、順序の反映といいます。今回は保存と反映を一つの同値にまとめます。

```lean
example (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
今回の同値では、左から右が反映、右から左が第6問の保存です。`.mp` と `.mpr` のどちらを使うかは、出発点の不等式で決まります。

### Lean での証明

```lean
example (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  change x + 1 ≤ y + 1 ↔ x ≤ y
  omega
```

</details>

## 第8問　1 だけ移す写像は順序同型

第7問の同値を全単射に添えると、何を記録できるでしょうか。

`OrderIso` は順序同型を表し、`α ≃o β` と書きます。`TextII.shiftOrderIso` の写像は第3問と同じです。

```lean
example (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整数を 1 だけ移す全単射は順序を保ち、反映します。第5問と合わせると、同じ写像でも注目する構造によって判定が変わることが分かります。

### Lean での証明

```lean
example (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  exact TextII.shiftOrderIff x y
```

</details>

### 紙で考える課題

整数の全単射 `n ↦ n + 1`、`n ↦ -n`、`n ↦ n` について、加法を保つか、通常の順序を保つかを表にしましょう。保つ場合は理由を、保たない場合は反例を書いてください。

<details>
<summary>紙の課題の解答例を開く</summary>

どの写像も整数全体からそれ自身への全単射です。逆写像は上から順に $n\mapsto n-1$、$n\mapsto -n$、恒等写像です。

| 写像 $f(n)$ | 加法を保つか | 順序を保つか |
| --- | --- | --- |
| $n+1$ | ×　$f(0+0)=1$、$f(0)+f(0)=2$ | ○　$m\le n$ なら $m+1\le n+1$ |
| $-n$ | ○　$-(m+n)=(-m)+(-n)$ | ×　$0<1$ ですが $0>-1$ です |
| $n$ | ○　どちらも $m+n$ です | ○　元の不等式のままです |

符号を変える写像では $m\le n$ と $-n\le -m$ が同値で、順序が逆転します。第5・6問の移動と比べると、加法の保存から順序の保存は導けず、その逆も成り立たないことが分かります。

</details>

## 第9問　等号だけの関係は半順序

順序を保つ全単射なら、いつでも順序を反映するでしょうか。まず `Bool` の二つの値を、等しいときだけ比較できるようにします。

`TextII.eqOrder x y` は `x = y` です。第12回で学んだ半順序の三条件を調べましょう。

```lean
example : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
等号の三つの性質から半順序が得られます。異なる二元 `false` と `true` はどちらの向きにも比較できないので、この順序は全順序ではありません。

### Lean での証明

```lean
example : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  refine ⟨?_, ?_, ?_⟩
  intro x
  rfl
  intro x y hxy hyx
  exact hxy
  intro x y z hxy hyz
  exact Eq.trans hxy hyz
```

</details>

## 第10問　二元の鎖の反射性

第9問の順序に、`false` から `true` への比較を一つ加えたらどうなるでしょうか。

`TextII.chainOrder x y` は `x = y ∨ (x = false ∧ y = true)` です。まず各元をそれ自身と比較します。

```lean
example : TextII.RelRefl TextII.chainOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
新しい比較を加えても、等号に当たる左側の条件が残るので反射性が成り立ちます。

### Lean での証明

```lean
example : TextII.RelRefl TextII.chainOrder := by
  intro x
  left
  rfl
```

</details>

## 第11問　二元の鎖の反対称性

第10問で加えた比較を逆にもたどれるとしたら、反対称性はどうなるでしょうか。

```lean
example : TextII.RelAntisymm TextII.chainOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
追加した比較は一方向だけです。行きも帰りもこの比較なら `false = true` になってしまうので、両向きに比較できるときは二元が等しくなります。

### Lean での証明

```lean
example : TextII.RelAntisymm TextII.chainOrder := by
  intro x y hxy hyx
  rcases hxy with he | ⟨hx, hy⟩
  exact he
  rcases hyx with he | ⟨hyf, hxt⟩
  exact he.symm
  have hbad : false = true := hx.symm.trans hxt
  cases hbad
```

</details>

## 第12問　二元の鎖の推移性

第11問では二元の往復を考えました。今度は二回続けて進むとき、中継点を省いても比較できるでしょうか。

```lean
example : TextII.RelTrans TextII.chainOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どちらかが等号なら、他方の比較を使えます。二回とも `false` から `true` へ進むことはできません。これで第10〜12問の三条件がそろいました。

### Lean での証明

```lean
example : TextII.RelTrans TextII.chainOrder := by
  intro x y z hxy hyz
  rcases hxy with he | ⟨hx, hy⟩
  subst x
  exact hyz
  rcases hyz with he | ⟨hyf, hz⟩
  subst z
  exact Or.inr ⟨hx, hy⟩
  have hbad : true = false := hy.symm.trans hyf
  cases hbad
```

</details>

## 第13問　等号だけの順序から鎖への恒等写像

等号だけの順序から二元の鎖へ、各元をそのまま送ります。出発側で比較できた組は移った先でも比較できますか。

`TextII.RelPreserving r s f` は、`r x y` から `s (f x) (f y)` が従うという条件です。`id` は恒等写像です。

```lean
example : TextII.RelPreserving TextII.eqOrder TextII.chainOrder id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出発側の比較はすべて等号なので、鎖の中にもあります。恒等写像はこの向きに順序を保ちます。

### Lean での証明

```lean
example : TextII.RelPreserving TextII.eqOrder TextII.chainOrder id := by
  intro x y hxy
  exact Or.inl hxy
```

</details>

## 第14問　鎖から逆にたどると順序を保たない

第13問の恒等写像を逆にたどると、鎖にある比較はすべて等号だけの順序に戻るでしょうか。

```lean
example : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`false` から `true` への比較は等号だけの順序にはありません。第13問の全単射は順序を保ちますが、反映しません。

### Lean での証明

```lean
example : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder id := by
  intro h
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  have hbad := h false true hft
  cases hbad
```

</details>

## 第15問　全順序からの順序を保つ単射は順序を反映する

第14問の反例では、出発側に比較できない二元がありました。定義域が全順序なら、順序を保つ単射は順序も反映するでしょうか。

終域には半順序だけを仮定します。`hf` は単射性、`hm` は順序の保存です。

```lean
example {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x ≤ y` が成り立たなければ、全順序性から `y < x` です。保存と反対称性から `f x = f y`、単射性から `x = y` が従い、矛盾します。

ここで `by_contra` が扱う `x ≤ y` は `LinearOrder` によって判定できます。任意の命題に対する古典論理の排中律を持ち込む必要はありません。

### Lean での証明

```lean
example {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  by_contra hn
  have hyx : y < x := lt_of_not_ge hn
  have hfyx : f y ≤ f x := hm (le_of_lt hyx)
  have he : f x = f y := le_antisymm hxy hfyx
  have heq : x = y := hf he
  exact hn (le_of_eq heq)
```

</details>

## 第16問　全順序からの単調な全単射とその逆写像

第15問の単射がさらに全射であれば、逆写像が順序を保つことをどう示せるでしょうか。

`e : α ≃ β` として、`β` の二元を `e.symm` で戻したときの比較を考えます。

```lean
example {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
終域で `u ≤ v` なら、`e (e.symm u) ≤ e (e.symm v)` です。第15問の反映により `e.symm u ≤ e.symm v` が得られます。

### Lean での証明

```lean
example {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  intro u v huv
  apply TextII.reflectsOrder e e.injective hm
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  exact huv
```

</details>

### 紙で考える課題

`Bool` に入れた `TextII.eqOrder` と `TextII.chainOrder` のハッセ図を描きましょう。第13・14問の恒等写像で、片方の向きだけが順序を保つのはなぜですか。第15問で定義域の全順序性をどこで使ったかも説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

ハッセ図では、自分自身との比較を省き、小さい元を下に置きます。二元しかないので、異なる二元を比較できるときだけ線が 1 本引かれます。

![左は eqOrder で false と true が孤立しています。右は chainOrder で下の false と上の true が一本の線でつながります。](world27-orders.svg)

- 第13問の向きでは、`eqOrder` で比較できる組は同じ値どうしです。`id` で移した先でも同じ値どうしは比較できます。
- 第14問の向きでは、`chainOrder false true` は成り立ちます。ところが `id` で戻すと `eqOrder false true` は `false = true` を要求します。この比較は左の図にありません。

第15問で全順序性が効くのは、$x\le y$ の否定から $y<x$ を得るところです。順序を保てば $f(y)\le f(x)$ です。仮定 $f(x)\le f(y)$ と終域の反対称性から $f(x)=f(y)$ となり、単射性から $x=y$ となって矛盾します。

左の図のような半順序では、$x\le y$ でも $y\le x$ でもない場合があります。全順序性はこの議論を保証する十分条件です。半順序でも、例えば同じ半順序からそれ自身への恒等写像は順序を反映します。

</details>

## 第17問　偶数の部分型に元を作る

整数の中から偶数だけを取り出すと、どんなデータが一つの元になるでしょうか。

`TextII.EvenInt` は整数と、それがある整数の 2 倍だという証明の組です。`Nonempty` を示すには一組あれば十分です。

```lean
example : Nonempty TextII.EvenInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
例えば 6 は 3 の 2 倍です。部分型の元 `x` からは、`x.val` で整数を、`x.property` で偶数であることの証明を取り出せます。

### Lean での証明

```lean
example : Nonempty TextII.EvenInt := by
  refine ⟨⟨6, ?_⟩⟩
  refine ⟨3, ?_⟩
  norm_num
```

</details>

## 第18問　偶数の加法についての閉性

第17問で作った型に加法を入れたいとき、整数として足した結果が型の中に戻ることをどう確かめますか。

```lean
example (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`2m + 2n = 2(m + n)` なので、整数の加法を偶数全体に制限できます。和の値と今の証明を組にすれば、和も `TextII.EvenInt` の元です。

### Lean での証明

```lean
example (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  rcases x.property with ⟨m, hm⟩
  rcases y.property with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  rw [hm, hn]
  ring
```

</details>

## 第19問　整数から偶数全体への単射性

整数 `n` を偶数 `2n` に送る `TextII.evenDouble` で、異なる入力の像が重なることはあるでしょうか。

出力の型は `TextII.EvenInt` です。整数としての値に注目しましょう。

```lean
example : Function.Injective TextII.evenDouble := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
部分型の元の等号から、その値の等号 `2 * m = 2 * n` が得られます。したがって `m = n` となり、この写像は単射です。

### Lean での証明

```lean
example : Function.Injective TextII.evenDouble := by
  intro m n h
  have hv := congrArg Subtype.val h
  change 2 * m = 2 * n at hv
  omega
```

</details>

## 第20問　整数から偶数全体への全射性

第19問の写像は偶数を一つも取りこぼさないでしょうか。偶数だという証明の中に、入力を探す手掛かりがあります。

```lean
example : Function.Surjective TextII.evenDouble := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`z.val = 2 * n` を満たす `n` が原像です。第19問では等号から値を取り出し、ここでは `Subtype.ext` で値の等号から部分型の等号に戻しました。

### Lean での証明

```lean
example : Function.Surjective TextII.evenDouble := by
  intro z
  rcases z.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  exact hn.symm
```

</details>

## 第21問　整数を 2 倍すると偶数全体への全単射になる

第19・20問から、各偶数に対応する入力の個数についてどこまで言えるでしょうか。

```lean
example : Function.Bijective TextII.evenDouble := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各偶数には原像がちょうど一つあります。この全単射から整数全体と偶数全体の濃度が等しいことが分かります。

### Lean での証明

```lean
example : Function.Bijective TextII.evenDouble := by
  constructor
  exact TextII.evenDoubleInj
  exact TextII.evenDoubleSurj
```

</details>

## 第22問　2 倍する写像は加法を保つ

第5問で加法を保たなかった移動と、今回の 2 倍する写像では、和を先に取ったときにどんな違いが出ますか。

```lean
example : TextII.PreservesAdd TextII.evenDouble := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`2(m + n) = 2m + 2n` が加法の保存を表します。第18問と同じ等式を、今度は写像の性質として読みました。

### Lean での証明

```lean
example : TextII.PreservesAdd TextII.evenDouble := by
  intro m n
  apply Subtype.ext
  change 2 * (m + n) = 2 * m + 2 * n
  ring
```

</details>

## 第23問　加法を保つ全単射の逆も加法を保つ

加法を保つ全単射の逆も加法を保つでしょうか。第16問の順序の場合を思い出し、今度は加法のある任意の二つの型で考えます。

`[Add α]` と `[Add β]` は加法が定義されているという仮定です。結合法則や交換法則は仮定していません。

```lean
example {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
終域の二元を `u, v` とします。`e.symm (u + v)` を `e` で写すと `u + v` です。`e.symm u + e.symm v` を写しても、加法の保存から `u + v` になります。`e` は単射なので元の二式は等しくなります。

### Lean での証明

```lean
example {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  intro u v
  apply e.injective
  rw [h (e.symm u) (e.symm v)]
  rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]
```

</details>

## 第24問　偶数から整数への逆写像も加法を保つ

第21問の全単射で偶数を整数に戻すとき、逆写像の式を計算せずに加法の保存を示せるでしょうか。

`TextII.evenEquiv` は `Equiv.ofBijective` で作った全単射です。順方向の写像は `TextII.evenDouble` です。

```lean
example : TextII.PreservesAdd TextII.evenEquiv.symm := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
順方向で和を保つことが分かれば、逆向きは第23問から従います。ここでの `Equiv.ofBijective` は逆写像を得るために古典的選択を使います。偶数の場合は値を 2 で割るという規則も書けます。

### Lean での証明

```lean
example : TextII.PreservesAdd TextII.evenEquiv.symm := by
  apply TextII.inversePreservesAdd
  exact TextII.evenDoubleAdd
```

</details>

## 第25問　加法同型から和の等式を取り出す

第21問の全単射と第22問の等式を組にすると、どのように使えるでしょうか。

`AddEquiv` は加法を保つ全単射をまとめた型で、`α ≃+ β` と書きます。`TextII.evenAddEquiv` はその一例です。

```lean
example (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
加法同型から、和を写す等式をそのまま取り出せます。逆向きの加法同型にも `.map_add` を使えます。

### Lean での証明

```lean
example (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  exact TextII.evenAddEquiv.map_add m n
```

</details>

## 第26問　2 倍する写像は乗法を保たない

同じ 2 倍の写像で、和を積に替えても第22問のような等式が成り立つでしょうか。

ここでは偶数の値を `.val` で取り出し、乗法の保存を整数の等式で表しています。

```lean
example : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
例えば両方の入力を 1 にします。積を 2 倍すると 2 ですが、各入力を 2 倍してから掛けると 4 です。これで 2 倍の写像は乗法を保たないと分かります。他の全単射の可能性はまだ残っています。

### Lean での証明

```lean
example : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  intro h
  have he := h 1 1
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  norm_num at he
```

</details>

## 第27問　1 は偶数ではない

第26問と異なる写像も調べたいところです。整数の乗法の単位元 1 は、偶数の中にもあるでしょうか。

```lean
example : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
ある整数 `n` について `1 = 2 * n` と仮定します。`n ≤ 0` なら右辺は 0 以下、`n ≥ 1` なら 2 以上です。どちらも 1 にはならないので、1 は偶数ではありません。

### Lean での証明

```lean
example : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  intro h
  rcases h with ⟨n, hn⟩
  omega
```

</details>

## 第28問　乗法を保つ全射では 1 の像が左単位元になる

乗法を保つ全射 `f` があるとすれば、`f 1` を左から掛けると任意の偶数 `y` はどう変わるでしょうか。

```lean
example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`y = f n` と書けるので、`f 1` を掛けても `f (1 * n) = f n = y` です。すべての偶数について言えるのは、`f` が全射だからです。

### Lean での証明

```lean
example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  rcases hs y with ⟨n, hn⟩
  have he := hm 1 n
  rw [one_mul, hn] at he
  exact he.symm
```

</details>

## 第29問　乗法を保つ全射は存在しない

第28問の等式が一つでも 0 でない偶数について成り立つと、`f 1` の値は何に限られるでしょうか。

この条件は、乗法を保つ全射の候補すべてに共通です。

```lean
example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
例えば 2 を変えずに保つには、`(f 1).val * 2 = 2` より `(f 1).val = 1` です。これは第27問に反します。写像の式を指定せずに、乗法を保つ全射の候補をすべて排除できました。

### Lean での証明

```lean
example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)
  change (f 1).val * 2 = 2 at he
  have hone : (f 1).val = 1 := by omega
  have hev := (f 1).property
  rw [hone] at hev
  exact TextII.oneNotEven hev
```

</details>

## 第30問　整数と偶数全体は乗法について同型でない

第29問では単射性を使いませんでした。乗法を保つ全単射があるという仮定のうち、どの部分を使えば矛盾するでしょうか。

```lean
example : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整数全体と偶数全体は加法について同型です。一方、乗法を保つ全射が存在しないので、乗法については同型になりません。

### Lean での証明

```lean
example : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMulSurj f hf.2 hm
```

</details>

### 紙で考える課題

整数全体から偶数全体への加法同型を、`n ↦ 2n` のほかにもう一つ見つけましょう。さらに、`1` の行き先と全射性に注目して、加法同型がこの二つに限られることを示してください。

<details>
<summary>紙の課題の解答例を開く</summary>

もう一つは $f(n)=-2n$ です。和を保つことは分配法則から分かります。偶数 $2m$ に対して原像は $-m$ だけなので、全単射です。

**なぜ二つで尽きるのでしょうか。** 任意の加法同型を $f$ とし、以下では $f(n)$ を整数として読みます。

1. $f(0)=f(0)+f(0)$ より $f(0)=0$ です。さらに $f(n)+f(-n)=f(0)$ より $f(-n)=-f(n)$ です。
2. $f(n+1)=f(n)+f(1)$ なので、帰納法で非負の整数について $f(n)=n f(1)$ が従います。負の整数についても 最初に示した符号の式から従います。
3. $f(1)$ は偶数なので、ある整数 $k$ で $f(1)=2k$ と書けます。全射性から $f(n)=2$ となる整数 $n$ があり、$2nk=2$、すなわち $nk=1$ です。整数の積なので $k=1$ または $k=-1$ です。

したがって $f(n)=2n$ または $f(n)=-2n$ です。どちらになるかは $f(1)$ だけで決まり、入力ごとに符号を選び直すことはできません。

</details>

## 第31問　正の自然数の最小元は 1

第29問では単位元に注目しました。今度は順序から決まる特別な元を探します。正の自然数全体で、どの元も下回れない数は何でしょうか。

`TextII.posOne` は正の自然数としての 1 です。`↑n` は自然数としての値 `n.val` を表します。

```lean
example (n : TextII.PosNat) : TextII.posOne ≤ n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数はどれも 1 以上です。1 自身もこの型の元なので、`TextII.posOne` は最小元です。

### Lean での証明

```lean
example (n : TextII.PosNat) : TextII.posOne ≤ n := by
  have hn := n.property
  change 1 ≤ n.val
  omega
```

</details>

## 第32問　順序を保つ全射は最小元を最小元に送る

第31問の最小元を順序を保つ全射で送ると、行き先でも最小元になるでしょうか。

一般の前順序で考えます。`ha` は、出発側の任意の元 `x` について `a ≤ x` を与えます。

```lean
example {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
終域の任意の `y` を `f x` と書けば、`a ≤ x` から `f a ≤ f x = y` です。全射性があるため、この比較は像の外に元を残さず、終域全体で成り立ちます。

### Lean での証明

```lean
example {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  rcases hs y with ⟨x, hx⟩
  have hax : a ≤ x := ha x
  have hfx : f a ≤ f x := hm hax
  rw [hx] at hfx
  exact hfx
```

</details>

## 第33問　正の自然数から整数への順序保存全射はない

第32問の行き先を整数全体にしてみましょう。最小元の像より小さい整数を作れますか。

```lean
example (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
順序を保つ全射 `f` があれば、正の自然数の最小元 1 の像は整数全体の最小元です。ところが整数 `f 1 - 1` は `f 1` より小さいので、矛盾します。

### Lean での証明

```lean
example (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  have h := TextII.monotoneImageLeast f hm hs TextII.posOne TextII.posOneLeast (f TextII.posOne - 1)
  omega
```

</details>

## 第34問　正の自然数と整数は通常の順序では同型でない

正の自然数と整数を、順序を保つ全単射で対応させることはできるでしょうか。第30問で全単射の候補を退けた手順を振り返りましょう。

```lean
example : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数から整数への順序同型があれば、順序を保つ全射でもあるはずです。第33問により、そのような写像は存在しません。

### Lean での証明

```lean
example : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMonotoneSurj f hm hf.2
```

</details>

## 第35問　同じ濃度でも順序同型とは限らない

第18回第53問では正の自然数と整数の濃度を比べました。第34問の結論と両立するのはなぜでしょうか。

```lean
example : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第18回第53問により、正の自然数全体と整数全体の間には全単射があります。しかし前者にある最小元が後者にはないので、第34問のとおり順序を保つ全単射はありません。濃度の一致だけから順序同型は導けません。

### Lean での証明

```lean
example : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  constructor
  exact TextII.posNatSameSizeInt
  exact TextII.noOrderBijection
```

</details>

### 紙で考える課題

第19回を振り返り、整数全体と有理数全体の濃度を比べましょう。次に「すぐ次の元がある」という性質を使って、通常の順序では順序同型にならないことを説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

第19回第17問と第45問で、整数全体と有理数全体はどちらも可算無限だと分かりました。整数を自然数で番号付けし、その番号の有理数を対応させれば全単射が得られます。

**すぐ次の元** とは、ある元より大きく、その間に他の元がない元のことです。整数では 0 のすぐ次は 1 です。

順序同型 $f:\mathbb Z\to\mathbb Q$ があれば、順序の保存と単射性から $f(0)<f(1)$ です。第19回第46問の稠密性により、その間に有理数があります。例えば

$$
q=\frac{f(0)+f(1)}{2}
$$

を取れます。全射性から $f(k)=q$ となる整数 $k$ があり、逆写像も順序を保ち単射なので $0<k<1$ となります。そのような整数はありません。

一般に、像の間にある元を逆写像で戻せば元の二点の間に入ります。これが「すぐ次の元がある」という性質を順序同型が保つ理由です。整数にも有理数にも最小元はありませんが、今回はこの性質で区別できます。

</details>

## 第36問　加法同型関係の反射性

二つの型の間に加法同型が存在することを、型どうしの関係として考えます。まず自分自身への加法同型には何を使えますか。

`TextII.AddIsoExists α β` は、`α ≃+ β` に少なくとも一つ元があるという命題です。

```lean
example (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
恒等写像は全単射で、どの和もそのまま返します。したがって加法同型が存在するという関係には反射性があります。

### Lean での証明

```lean
example (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  exact ⟨AddEquiv.refl α⟩
```

</details>

## 第37問　加法同型関係の対称性

第36問の関係で、二つの型の順を入れ替えても同型の存在が言えるでしょうか。第23問で示した逆写像の性質を思い出しましょう。

```lean
example {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
加法同型の逆写像も加法同型です。逆向きの同型を一つ与えられたので、関係の対称性が従います。

### Lean での証明

```lean
example {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩
```

</details>

## 第38問　加法同型関係の推移性

第37問では矢印を逆にしました。では、`α` から `β`、`β` から `γ` への加法同型をつなぐとどうなりますか。

```lean
example {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`e.trans f` は先に `e`、次に `f` を使う加法同型です。これで推移性も得られ、第36〜38問から加法同型が存在するという関係は同値関係になります。

### Lean での証明

```lean
example {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  rcases h₁ with ⟨e⟩
  rcases h₂ with ⟨f⟩
  exact ⟨e.trans f⟩
```

</details>

## 第39問　整数全体と偶数全体は加法同型

第30問で乗法については同型にならなかった整数全体と偶数全体です。加法に注目すると、どの写像で同型の存在を示せますか。

```lean
example : TextII.AddIsoExists ℤ TextII.EvenInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`n ↦ 2n` は整数全体と偶数全体の間の加法同型です。同じ二つの集合でも、加法と乗法では同型の有無が変わります。

### Lean での証明

```lean
example : TextII.AddIsoExists ℤ TextII.EvenInt := by
  exact ⟨TextII.evenAddEquiv⟩
```

### 第27回のまとめ

#### 全単射にどんな条件を加えるか
正の自然数には最小元があり、整数にはありません。順序を保つ全射は最小元を最小元に送るので、冒頭の二つの集合は同じ濃度でも通常の順序では同型になりません。全単射で要素を対応させた上で、どの演算や関係を保ちたいのかが大切です。

#### 順序の保存と反映
`x ≤ y` から `f x ≤ f y` を導くのが保存、逆向きに導くのが反映です。整数を 1 だけ移す写像には両方が成り立ちます。第13・14問の二つの半順序では、比較できなかった二元が移った先で比較できました。定義域が全順序なら、反対向きの比較も使えるため、順序を保つ単射は必ず順序を反映します。

#### 同型を作る方法と、存在を否定する方法
整数を 2 倍する写像は偶数全体への加法同型です。恒等写像・逆写像・合成を使えば、加法同型が存在するという関係の反射性・対称性・推移性が分かります。

一方、乗法を保つ全射なら 1 の像をどの偶数に掛けても、その偶数は変わらないはずです。2 に掛けてみると、その値は 1 に限られ、偶数にはなりません。単位元や最小元のように、どの候補でも保たれる性質を探すと、すべての候補を一度に退けられます。

#### 比較の判定と古典的選択
第15問の `by_contra` は `LinearOrder` が与える比較の判定を使います。第15問の証明に、任意の命題を対象とする排中律は要りません。第24・25・39問で使う同型は、`Equiv.ofBijective` で逆写像を作る際に `Classical.choice` に依存します。偶数を 2 で割る規則を直接書くこともできます。第35問の濃度の一致にも、第18回の定理を通じて古典的選択が含まれます。

#### 数の構成とのつながり
[第26回「整数・有理数・実数の構成」](world26.md) に登場する二通りの実数の構成を比べるときも、加法・乗法・順序を一緒に保つ対応が問題になります。二つの構成が完備順序体として同型であることの証明は、ここでは扱いません。

第26回と第27回を終えると、[第28回「基本演習」](world28.md) に進めます。

</details>
