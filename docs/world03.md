# 第3ワールド：含意と同値

対応：Math215 第II巻 第3章（本文137〜140ページ）。添付の第16回講座を基に構成。教科書なしでもゲーム内で学習可能。

## 真理値表

| P | Q | P→Q | ¬P∨Q | ¬(P→Q) | P∧¬Q | 逆 | 裏 | 対偶 | P↔Q |
|---|---|---|---|---|---|---|---|---|---|
| 真 | 真 | 真 | 真 | 偽 | 偽 | 真 | 真 | 真 | 真 |
| 真 | 偽 | 偽 | 偽 | 真 | 真 | 真 | 真 | 偽 | 偽 |
| 偽 | 真 | 真 | 真 | 偽 | 偽 | 偽 | 偽 | 真 | 偽 |
| 偽 | 偽 | 真 | 真 | 偽 | 偽 | 真 | 真 | 真 | 真 |

元と対偶、逆と裏の列を比較する。否定は裏とは異なる。任意の命題について含意と選言の同値、含意の否定の変形、対偶から元の命題への方向では古典論理を用いる。

## 学習順序と模範解答

### 1. 偽の仮定を持つ含意

3は4の倍数でも偶数でもありません。それでも「3が4の倍数ならば3は偶数」は真です。仮定が偽なら、その仮定から矛盾を導くことで含意を証明できます。新しい tactic `exfalso` はゴールを False に変更します。

```lean
example : (4 : ℤ) ∣ 3 → Even (3 : ℤ) := by
  intro h
  exfalso
  norm_num at h
```

`exfalso` は新しい仮定を導入しません。既にある偽の仮定から矛盾を示しました。含意全体が真であることと、結論が真であることは別です。

### 2. 含意の結論そのものは偽

前問で証明した含意の結論は「3は偶数」です。本問ではその否定を証明します。整数の偶数条件を余りの条件に直す定理 `Int.even_iff` を使います。

```lean
example : ¬ Even (3 : ℤ) := by
  rw [Int.even_iff]
  norm_num
```

含意が真であっても結論が真とは限りません。P → Q と P の両方があって初めて Q が導けます。

### 3. 含意を選言で表す

命題 P → Q が偽なのは P が真かつ Q が偽のときだけです。¬ P ∨ Q が偽となるのも同じ場合です。今回は真理値表ではなく、順方向は P の真偽、逆方向は選言の分解で証明します。

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  constructor
  intro h
  by_cases hp : P
  right
  apply h
  exact hp
  left
  exact hp
  intro h hp
  rcases h with hnp | hq
  exfalso
  apply hnp
  exact hp
  exact hq
```

含意と選言を結び付けました。任意の P に対する順方向の `by_cases` は古典論理を利用します。逆方向は排中律なしで証明できます。この定理を TextII.impAsOr として再利用します。

### 4. 含意の否定を導く

含意の否定は「P が成り立ち、Q が成り立たない」です。前問の含意と選言の同値、第2ワールドで証明した De Morgan の法則、二重否定の除去を順に使います。

```lean
example (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
  rw [TextII.impAsOr P Q]
  rw [TextII.deMorganOr (¬ P) Q]
  rw [Classical.not_not]
```

反例とは仮定を満たし結論を満たさない例です。最後の二重否定の除去と最初の同値には古典論理を用いています。

### 5. 元の命題と対偶の同値

P → Q の逆は Q → P、裏は ¬ P → ¬ Q、対偶は ¬ Q → ¬ P です。元と対偶は同値です。順方向では P から Q を得て矛盾を示し、逆方向は背理法を使います。

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  constructor
  intro h hnq hp
  apply hnq
  apply h
  exact hp
  intro h hp
  by_contra hnq
  apply h hnq
  exact hp
```

順方向は古典論理なしで証明できます。逆方向では任意の命題 Q に対する古典的背理法を使いました。`exfalso` と異なり、`by_contra` は結論の否定を仮定します。定理 TextII.contraIff を後で使います。

### 6. 反例：逆は真とは限らない

4の倍数ならば偶数ですが、その逆は一般に偽です。n = 2 は偶数なのに4の倍数ではありません。裏も同じ反例で偽になります。

```lean
example : ¬ (∀ n : ℤ, Even n → 4 ∣ n) := by
  intro h
  have he : Even (2 : ℤ) := ⟨1, rfl⟩
  have h4 : (4 : ℤ) ∣ 2 := h 2 he
  norm_num at h4
```

元の命題の真偽と逆の真偽は一般に独立です。`have` には既存の証明を項として与えられます。今回はネストした tactic ブロックを使わずに補助命題を作りました。

### 7. 必要条件と十分条件：4の倍数ならば偶数

P → Q がすべての対象について成り立つとき、P は Q の十分条件、Q は P の必要条件です。4の倍数であることは偶数であるための十分条件です。n = 4k と書き、n = 2(2k) を示しましょう。

```lean
example : ∀ n : ℤ, 4 ∣ n → Even n := by
  intro n h
  rcases h with ⟨k, hk⟩
  rw [even_iff_two_dvd]
  use 2 * k
  rw [hk]
  ring
```

偶数であることは4の倍数であるための必要条件です。`even_iff_two_dvd` は偶数の定義 n = k + k と2の倍数という表現を結び付けます。この証明を TextII.evenOfFour として利用します。

### 8. 同値から順方向を取り出す

同値 h : P ↔ Q から `h.mp : P → Q` を取り出せます。`.mp` は tactic ではなく証明の項を作る記法です。

```lean
example (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  apply h.mp
  exact hp
```

`apply h.mp` は Q を示すために P を示せばよい、という逆向きのゴール操作です。含意そのものは P → Q であり、向きは変わりません。

### 9. 同値から逆方向を取り出す

今度は h : P ↔ Q から `h.mpr : Q → P` を取り出します。左から右は mp、右から左は mpr です。

```lean
example (P Q : Prop) (h : P ↔ Q) (hq : Q) : P := by
  apply h.mpr
  exact hq
```

同値を使うときは、いまのゴールと持っている仮定を見て、必要な方向を選択しましょう。

### 10. 同値と双方向の含意

同値 P ↔ Q は、P → Q と Q → P の両方が成り立つことです。両方偽でも同値は真になります。教科書では結合記号と論理式全体の同値性を区別しますが、Leanでは任意の P,Q について ↔ を証明します。

```lean
example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  constructor
  intro h
  constructor
  exact h.mp
  exact h.mpr
  intro h
  rcases h with ⟨hpq, hqp⟩
  constructor
  exact hpq
  exact hqp
```

同値を組み立てるには constructor、同値から方向を取り出すには mp と mpr を使えます。この命題は古典論理を必要としません。

### 11. 対偶の定理を具体的な整数に使う

既に証明した TextII.contraIff と TextII.evenOfFour を組み合わせます。偶数でなければ4の倍数でない、という命題は4の倍数ならば偶数であるという命題の対偶です。

```lean
example (n : ℤ) : ¬ Even n → ¬ (4 ∣ n) := by
  apply (TextII.contraIff (4 ∣ n) (Even n)).mp
  exact TextII.evenOfFour n
```

一般的な論理法則に具体的な命題を代入できました。証明済みの定理を組み合わせることで、同じ議論を繰り返さずに済みます。

### 12. 演習3.6(1)：逆を対偶で証明する

「n が偶数なら n² は偶数」の逆は真でしょうか。今回は逆の対偶「n が偶数でなければ n² も偶数でない」を示します。整数について偶数でないことは奇数であることと同値です。

```lean
example (n : ℤ) : Even (n ^ 2) → Even n := by
  apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr
  rw [Int.not_even_iff_odd, Int.not_even_iff_odd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2 + 2 * k
  rw [hk]
  ring
```

逆が真であることは独立に証明する必要があります。奇数 n = 2k+1 の平方は 2(2k²+2k)+1 です。この定理を TextII.evenOfSquare として再利用します。

### 13. 演習3.6(2)：元の命題の対偶

今度は元の命題「n が偶数なら n² は偶数」の対偶です。第12問では逆の対偶を示しましたが、本問では元の命題を示します。二つを混同しないようにしましょう。

```lean
example (n : ℤ) : ¬ Even (n ^ 2) → ¬ Even n := by
  apply (TextII.contraIff (Even n) (Even (n ^ 2))).mp
  rw [even_iff_two_dvd, even_iff_two_dvd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2
  rw [hk]
  ring
```

n = 2k なら n² = 2(2k²) です。元の命題を証明することでその対偶が得られました。

### 14. 演習3.7(1)①：十分条件の証明

n が4の倍数であることは、n² が4の倍数となるための十分条件でしょうか。十分性を示すため、条件を仮定して結論を導きます。

```lean
example (n : ℤ) : 4 ∣ n → 4 ∣ n ^ 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  use 4 * k ^ 2
  rw [hk]
  ring
```

n = 4k なら n² = 4(4k²) です。十分条件は矢印の出発点です。必要性は次の問題で検討します。

### 15. 演習3.7(1)②：必要条件ではない

必要性を確かめるには、矢印を逆にして考えます。n = 2 のとき n² = 4 ですが n は4の倍数ではありません。

```lean
example : ¬ (∀ n : ℤ, 4 ∣ n ^ 2 → 4 ∣ n) := by
  intro h
  have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩
  have h4 : (4 : ℤ) ∣ 2 := h 2 hs
  norm_num at h4
```

4の倍数であることは平方が4の倍数となるための十分条件ですが、必要条件ではありません。具体的な反例で必要性を否定しました。

### 16. 演習3.7(2)：必要十分条件

今度は n が偶数であることが n² が4の倍数であるための必要十分条件となることを示します。順方向は具体的な証人、逆方向は二つの証明済みの定理を組み合わせます。

```lean
example (n : ℤ) : Even n ↔ 4 ∣ n ^ 2 := by
  constructor
  intro h
  rw [even_iff_two_dvd] at h
  rcases h with ⟨k, hk⟩
  use k ^ 2
  rw [hk]
  ring
  intro h
  apply TextII.evenOfSquare n
  apply TextII.evenOfFour (n ^ 2)
  exact h
```

逆方向の推論は 4 ∣ n² → Even (n²) → Even n です。`apply` でこの流れを逆にたどりました。偶数であることは必要条件でも十分条件でもあります。

### 17. 確認問題 R2.3：偽の仮定から何が言えるか

P を「2は奇数」、Q を「3は偶数」とします。P → Q、Q、¬ P ∨ Q の真偽を先に考えましょう。P → Q が真だから Q が真、という推論には何が欠けているでしょうか。Leanでは含意と結論の否定を同時に証明します。

```lean
example : (Odd (2 : ℤ) → Even (3 : ℤ)) ∧ ¬ Even (3 : ℤ) := by
  constructor
  rw [TextII.impAsOr]
  left
  rw [Int.odd_iff]
  norm_num
  rw [Int.even_iff]
  norm_num
```

P → Q は真、Q は偽、¬ P ∨ Q は真です。Q を導くために欠けているのは P の証明です。今回学んだ含意・同値・対偶・必要十分条件を、自分の言葉でも説明してください。

## 紙で考える確認課題

- 演習3.6：元、逆、対偶を書き、真偽を判定してから第12〜13問を解く。三つとも真だが、逆には独立の証明が必要。
- 演習3.7：4の倍数は十分だが必要でない。偶数は必要十分。第14〜16問を解く前に二方向の含意を書き出す。
- R2.3：P = Odd 2、Q = Even 3。含意は真、結論は偽、¬P∨Q は真。Q を導くためには P の証明が必要。

講座との変更：Typewriterの制約を踏まえ、ネストした have の証明は使わず、具体的な証人を項で与えるか、`norm_num at` で偽の仮定を処理する。含意の否定は前ワールドの TextII.deMorganOr を再利用する。mp/mpr を独立した練習に分けた。
