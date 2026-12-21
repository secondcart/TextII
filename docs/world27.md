# 第27回　構造として数学を見る

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全39問。同じ濃度の集合で、加法や順序まで保存できるかを調べることが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World27Supplement.lean)

## 第1問　1だけ移動する写像の左逆

全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

ここで示すのは `n + 1 - 1 = n` です。

```lean
example (n : ℤ) : (n + 1) - 1 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整数を 1 だけ増やしてから 1 引くと、出発した整数に戻ります。この向きの復元式は平行移動の単射性を保証します。

### Lean での証明

```lean
example (n : ℤ) : (n + 1) - 1 = n := by
  omega
```

</details>

## 第2問　1だけ移動する写像の右逆

全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

ここで示すのは `n - 1 + 1 = n` です。

```lean
example (n : ℤ) : (n - 1) + 1 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先に 1 を引き、その結果に 1 を足すと指定した整数が得られます。どの整数にも移動前の原像があるため、全射性も分かります。

### Lean での証明

```lean
example (n : ℤ) : (n - 1) + 1 = n := by
  omega
```

</details>

## 第3問　全単射の情報を取り出す

全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

`Equiv` は写像・逆写像・二つの逆写像の性質をまとめた型です。

```lean
example : Function.Bijective TextII.shiftEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
逆方向の対応まで備えた全単射から、順方向が単射かつ全射という情報を取り出せます。同じ対応を写像として利用できるわけです。

### Lean での証明

```lean
example : Function.Bijective TextII.shiftEquiv := by
  constructor
  exact TextII.shiftEquiv.injective
  exact TextII.shiftEquiv.surjective
```

</details>

## 第4問　逆写像との合成

全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

二つの合成を別々に確認します。

```lean
example (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正逆どちらの順で合成しても出発点に戻ります。二つの復元式を持つので、平行移動は入力側でも出力側でも取り消せます。

### Lean での証明

```lean
example (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  constructor
  exact TextII.shiftEquiv.symm_apply_apply n
  exact TextII.shiftEquiv.apply_symm_apply n
```

</details>

## 第5問　全単射でも加法を保たない

記述式の全単射だけではなく指定された演算や関係の保存（逆方向も）を確認する必要があります。一つの写像の失敗は二対象の非同型を意味しません。

```lean
example : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1 だけ移動する写像が加法を保つと仮定して、二つの入力をともに 0 とする。和を先に取ると出力は 1 であるが、出力どうしを加えると 2 になる。したがって加法を保たない。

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

全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

式を整理して `x + 1 ≤ y + 1` という形で考えてみましょう。

```lean
example : Monotone TextII.shiftEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x ≤ y の両辺に同じ 1 を足しても大小は変わりません。この平行移動は全単射であることに加えて順序も保ちます。

### Lean での証明

```lean
example : Monotone TextII.shiftEquiv := by
  intro x y hxy
  change x + 1 ≤ y + 1
  omega
```

</details>

## 第7問　順序の保存と反映

全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

式を整理して `x + 1 ≤ y + 1 ↔ x ≤ y` という形で考えてみましょう。

```lean
example (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
変換後の不等式から両辺の 1 を引けば、もとの不等式に戻ります。順方向の保存と逆方向の反映がそろいました。

### Lean での証明

```lean
example (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  change x + 1 ≤ y + 1 ↔ x ≤ y
  omega
```

</details>

## 第8問　OrderIsoは順序の同値を持つ

全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

`Equiv` は全単射のみ、`OrderIso` は順序の保存と反映まで含むデータです。

```lean
example (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
順序同型は、変換前後の比較が同値であることを持っています。平行移動で確かめた二方向の含意を一つの性質として使えます。

### Lean での証明

```lean
example (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  exact TextII.shiftOrderIff x y
```

</details>

## 第9問　等号だけの関係は半順序

順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

反射性・反対称性・推移性を示します。

```lean
example : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
等号だけを比較として認めても、反射性・反対称性・推移性はすべて成立します。異なる二元を比較できなくても半順序です。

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

順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

ここで示すのは `TextII.RelRefl TextII.chainOrder` です。

```lean
example : TextII.RelRefl TextII.chainOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二元の鎖では等しい場合も順序に含めています。したがって `false` も `true` も自分自身以下です。

### Lean での証明

```lean
example : TextII.RelRefl TextII.chainOrder := by
  intro x
  left
  rfl
```

</details>

## 第11問　二元の鎖の反対称性

順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

途中で `false = true` が分かると、どの条件に使えるでしょうか。

```lean
example : TextII.RelAntisymm TextII.chainOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
異なる二元の間で許されるのは `false` から `true` への向きだけです。両方向に比較できたなら、二元は等しいと分かります。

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

順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

最初の関係を場合分けします。

```lean
example : TextII.RelTrans TextII.chainOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二回続けて狭い意味で増えるには三つの異なる値が必要です。二元の鎖では少なくとも一方が等号となり、両端の比較が従います。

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

## 第13問　半順序の反例：正方向は順序を保つ

順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

二元と元の関係を取ります。

```lean
example : TextII.RelPreserving TextII.eqOrder TextII.chainOrder (fun x => x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
等号だけの順序で比較できる二元は同じ値です。恒等写像で二元の鎖へ移した後にも等しいので、順序は保たれます。

### Lean での証明

```lean
example : TextII.RelPreserving TextII.eqOrder TextII.chainOrder (fun x => x) := by
  intro x y hxy
  exact Or.inl hxy
```

</details>

## 第14問　半順序の反例：逆方向は順序を保たない

順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

恒等写像は全単射ですが、比較不能な元がある半順序では逆方向まで保存するとは限りません。

```lean
example : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder (fun x => x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
鎖では `false ≤ true` ですが、等号だけの順序ではこの二元を比較できません。値を変えない全単射でも逆向きの順序保存は破れます。

### Lean での証明

```lean
example : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder (fun x => x) := by
  intro h
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  have hbad := h false true hft
  cases hbad
```

</details>

## 第15問　全順序を定義域とする単射は順序を反映する

順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

全射性はまだ不要です。定義域の全順序性・終域の反対称性・単射性・順序保存が重要です。

```lean
example {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x ≤ y が偽なら全順序性から y < x です。単調性から f y ≤ f x も得られ、仮定と合わせると出力は等しくなります。これは単射性に反します。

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

## 第16問　全順序からの順序を保つ全単射の逆も順序を保つ

順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

式を整理して `u ≤ v` という形で考えてみましょう。

```lean
example {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全単射の逆で得た二元を元の写像に通すと、比較したかった出力に戻ります。順序の反映を使って逆写像の単調性が従います。

### Lean での証明

```lean
example {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  intro u v huv
  apply TextII.reflectsOrder e e.injective hm
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  exact huv
```

</details>

## 第17問　部分型の元を構成する

整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

ここで示すのは `Nonempty TextII.EvenInt` です。

```lean
example : Nonempty TextII.EvenInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
6 = 2 × 3 なので、整数 6 とこの等式の証明を組にすれば偶数の型の元になります。これで型が空でないことも分かります。

### Lean での証明

```lean
example : Nonempty TextII.EvenInt := by
  refine ⟨⟨6, ?_⟩⟩
  refine ⟨3, ?_⟩
  norm_num
```

</details>

## 第18問　偶数の加法についての閉性

整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

xが偶数であることを利用します。

```lean
example (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの偶数を 2m、2n と書けば和は 2(m + n) です。和が再び偶数になるので、偶数の型の中で加法を定められます。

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

整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

途中で `↑(TextII.evenDouble m) = ↑(TextII.evenDouble n)` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Injective TextII.evenDouble := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整数を 2 倍した結果が等しければ、共通の因子 2 を消して元の整数の等号を得られます。この対応は単射です。

### Lean での証明

```lean
example : Function.Injective TextII.evenDouble := by
  intro m n h
  have hv := congrArg (fun z : TextII.EvenInt => z.val) h
  change 2 * m = 2 * n at hv
  omega
```

</details>

## 第20問　整数から偶数全体への全射性

整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。

```lean
example : Function.Surjective TextII.evenDouble := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
偶数であることの証明には、ある整数 n の 2 倍であるという情報があります。そこから n を取り出せば原像が見つかります。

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

## 第21問　整数と偶数全体は同じ濃度

整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

入力が重ならないことと、出力に漏れがないことを分けて考えます。それぞれにどの補題を使えるでしょうか。

```lean
example : Function.Bijective TextII.evenDouble := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 倍写像は整数ごとに異なる偶数を割り当て、すべての偶数を尽くします。したがって整数全体と偶数全体は等濃です。

### Lean での証明

```lean
example : Function.Bijective TextII.evenDouble := by
  constructor
  exact TextII.evenDoubleInj
  exact TextII.evenDoubleSurj
```

</details>

## 第22問　2倍する写像は加法を保つ

偶数の加法は閉性を証明した後、`instance : Add EvenInt` で定義しました。`Add` だけでは結合性などは仮定されません。

```lean
example : TextII.PreservesAdd TextII.evenDouble := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2(m + n) = 2m + 2n なので、二数を足してから写しても、先に写してから足しても一致します。これが加法を保つという条件です。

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

整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

二項演算の存在だけを仮定し、群や環の法則は使いません。

```lean
example {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
終域の二元を逆写像で戻して和を取る。この和を元の写像で送ると、加法の保存と逆写像の性質から初めの二元の和になる。両辺に逆写像を作用させれば求める等式が得られる。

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

整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

一般の逆写像の定理を適用します。

```lean
example : TextII.PreservesAdd TextII.evenEquiv.symm := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
偶数の和を半分にした値は、それぞれを半分にして足した値と一致します。順方向の加法保存と単射性を使って逆方向にも等式を移せます。

### Lean での証明

```lean
example : TextII.PreservesAdd TextII.evenEquiv.symm := by
  apply TextII.inversePreservesAdd
  exact TextII.evenDoubleAdd
```

</details>

## 第25問　AddEquivから加法の保存を取り出す

`AddEquiv` は加法を保つ `Equiv` です。構造を含む型を用意すれば同じ性質を毎回証明し直す必要はありません。

```lean
example (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
加法同型には加法を保つという証明が含まれています。したがって和の像と像の和の等式を、同型の性質として直接使えます。

### Lean での証明

```lean
example (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  exact TextII.evenAddEquiv.map_add m n
```

</details>

## 第26問　2倍する写像は乗法を保たない

2 倍してから掛ける場合と、掛けてから 2 倍する場合とで、係数 2 は何回現れるでしょうか。

```lean
example : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
入力をともに 1 に選ぶ。積を取ってから 2 倍すると 2 になるが、それぞれを 2 倍してから積を取ると 4 になる。この一組で等式が成立しないので乗法は保存されない。

### Lean での証明

```lean
example : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  intro h
  have he := h 1 1
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  norm_num at he
```

</details>

## 第27問　1は偶数ではない

偶数の範囲に乗法の単位元の候補 1 が入るかを確かめます。もし 1 = 2n なら、左辺と右辺の偶奇は一致するでしょうか。

```lean
example : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
整数 n が 0 以下なら 2n も 0 以下であり、n が 1 以上なら 2n は 2 以上になる。この二つの場合で整数を尽くすから、2n が 1 になることはない。

### Lean での証明

```lean
example : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  intro h
  rcases h with ⟨n, hn⟩
  omega
```

</details>

## 第28問　乗法を保つ全射は1の像を左単位元に送る

乗法を保つ全射なら 1 の行き先は、すべての出力に掛けても値を変えません。偶数だけからなる集合にそのような元があるでしょうか。

途中で `↑(f (1 * n)) = ↑(f 1) * ↑(f n)` が分かると、どの条件に使えるでしょうか。

```lean
example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の偶数 y を全射性により f n と書きます。積が保たれるなら f 1 と y の積は f (1 × n) = y となり、f 1 は左単位元です。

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

乗法を保つ全射なら 1 の行き先は、すべての出力に掛けても値を変えません。偶数だけからなる集合にそのような元があるでしょうか。

全射性だけで矛盾します。特定の写像の失敗ではなく、すべての候補を排除します。

```lean
example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
y = 2 に左単位元の条件を使うと、f 1 の値は 1 でなければなりません。1 は偶数ではないため、そのような全射は存在しません。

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

乗法を保つ全射なら 1 の行き先は、すべての出力に掛けても値を変えません。偶数だけからなる集合にそのような元があるでしょうか。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
乗法同型があれば、乗法を保つ全射が得られます。偶数の中に乗法単位元がないことからこの可能性は排除されます。

### Lean での証明

```lean
example : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMulSurj f hf.2 hm
```

</details>

## 第31問　正の自然数の最小元は1

最小元の存在は順序を保つ全射で引き継がれます。正の自然数には最小元があり、整数にはないという違いを使います。

途中で `0 < ↑n` が分かると、どの条件に使えるでしょうか。

```lean
example (n : TextII.PosNat) : TextII.posOne ≤ n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数はすべて 1 以上で、1 自身も正の自然数です。これで 1 が台集合に属する最小元だと分かります。

### Lean での証明

```lean
example (n : TextII.PosNat) : TextII.posOne ≤ n := by
  have hn := n.property
  change 1 ≤ n.val
  omega
```

</details>

## 第32問　順序を保つ全射は最小元を最小元に送る

最小元の存在は順序を保つ全射で引き継がれます。正の自然数には最小元があり、整数にはないという違いを使います。

途中で `a ≤ x` が分かると、どの条件に使えるでしょうか。

```lean
example {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
終域の任意の元を全射性で f x と書きます。最小元 a に対する a ≤ x を写せば f a ≤ f x なので、f a は終域の最小元です。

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

最小元の存在は順序を保つ全射で引き継がれます。正の自然数には最小元があり、整数にはないという違いを使います。

途中で `f TextII.posOne ≤ f TextII.posOne - 1` が分かると、どの条件に使えるでしょうか。

```lean
example (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の自然数の最小元は 1 である。順序を保つ全射 f があれば、どの整数もある n の像なので f(1) が整数全体の最小元になるはずである。ところが f(1)−1 はそれより小さい。

### Lean での証明

```lean
example (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  have h := TextII.monotoneImageLeast f hm hs TextII.posOne TextII.posOneLeast (f TextII.posOne - 1)
  omega
```

</details>

## 第34問　自然数と整数は通常の順序について同型でない

最小元の存在は順序を保つ全射で引き継がれます。正の自然数には最小元があり、整数にはないという違いを使います。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数には最小元 1 があります。整数ではどの候補も 1 引けばさらに小さくなるため、最小元を保つ全射を作れません。

### Lean での証明

```lean
example : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMonotoneSurj f hm hf.2
```

</details>

## 第35問　同じ濃度でも順序同型とは限らない

正の自然数と整数は同じ濃度でした。それを証明した全単射に、順序を保つという条件も加えられるかを調べます。

```lean
example : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の自然数と整数の間には全単射がある。しかし最小元を持つ集合からの順序を保つ全射は、最小元を行き先の最小元に送る。整数には最小元がないので順序を保つ全単射は取れない。

### Lean での証明

```lean
example : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  constructor
  exact TextII.posNatSameSizeInt
  exact TextII.noOrderBijection
```

</details>

## 第36問　加法同型関係の反射性

加法を保つ全単射が存在することを二つの型の間の関係とみます。恒等写像、逆写像、合成写像のどれが必要か考えます。

ここで示すのは `TextII.AddIsoExists α α` です。

```lean
example (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
恒等写像は全単射であり、和の値も変えません。したがってどの加法構造も自分自身と加法同型です。

### Lean での証明

```lean
example (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  exact ⟨AddEquiv.refl α⟩
```

</details>

## 第37問　加法同型関係の対称性

加法を保つ全単射が存在することを二つの型の間の関係とみます。恒等写像、逆写像、合成写像のどれが必要か考えます。

ここで示すのは `TextII.AddIsoExists β α` です。

```lean
example {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
加法同型を逆向きに使っても和が保たれます。よって一方向に加法同型が存在すれば、逆方向にも存在します。

### Lean での証明

```lean
example {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩
```

</details>

## 第38問　加法同型関係の推移性

加法を保つ全単射が存在することを二つの型の間の関係とみます。恒等写像、逆写像、合成写像のどれが必要か考えます。

ここで示すのは `TextII.AddIsoExists α γ` です。

```lean
example {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの加法同型を順に使うと、双方の段階で和が保たれます。合成も全単射なので、両端の構造は加法同型になります。

### Lean での証明

```lean
example {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  rcases h₁ with ⟨e⟩
  rcases h₂ with ⟨f⟩
  exact ⟨e.trans f⟩
```

</details>

## 第39問　総仕上げ：整数と偶数全体は加法同型

同じ台集合や濃度だけでなく、注目する構造を指定することが大切です。実数の二つの構成の完備順序体としての同型はここでは証明しません。

```lean
example : TextII.AddIsoExists ℤ TextII.EvenInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整数を 2 倍する全単射は加法も保ちます。整数全体と偶数全体は加法について同型ですが、乗法まで保つことはできません。

### Lean での証明

```lean
example : TextII.AddIsoExists ℤ TextII.EvenInt := by
  exact ⟨TextII.evenAddEquiv⟩
```

</details>
