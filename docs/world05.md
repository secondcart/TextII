# 第5ワールド「恒真式と推論」

Math215 第II巻第5章（145〜147ページ）に対応。別の教科書がなくても読めるゲームを目指す。元資料は第18回講座本文。古典論理の恒真性と Lean の構成的導出を区別する。

## 学習順序

| 問 | 内容 | 対応 |
|---:|---|---|
| 1 | 排中律：どちらか一方は成り立つ | 5.1 / 例題18.1 |
| 2 | 真理値表を計算する：Bool と decide | 5.1 / 補足3・11 |
| 3 | 含意は一般には恒真式ではない | 5.1 / 例題18.2 |
| 4 | 含意と選言：構成的な方向 | 5.2 / 例題18.3 |
| 5 | 二重否定の除去と導入 | 5.2 / 例題18.4 |
| 6 | De Morganの法則：連言の否定と古典論理 | 5.2 / 例題18.5 |
| 7 | De Morganの法則：選言の否定 | 5.2 / 例題18.6 |
| 8 | 同値と双方向の含意：証明項で組み立てる | 5.2 / 例題18.7 |
| 9 | 前件肯定：後ろ向き推論 | 5.3 / 例題18.8 |
| 10 | 前件肯定：前向き推論 | 5.3 / 補足6.2 |
| 11 | 前件肯定：have で元の仮定も残す | 5.3 / 補足6.4 |
| 12 | 前件肯定を恒真式として表す | 5.3 / 例題18.9 |
| 13 | 後件否定：対偶による推論 | 5.3 / 例題18.10 |
| 14 | 誤った推論：後件肯定の反例 | 5.3 / 例題18.11 |
| 15 | 具体的な証人を与える存在証明 | 5.4 / 例題18.12 |
| 16 | 場合分けによる存在証明の論理構造 | 5.4 / 例題18.13 |
| 17 | 決定可能性が与えられた命題の排中律 | 5.4 / 例題18.14 |
| 18 | 演習5.2(1a)：真理値表で同値を確認する | 5.5 / 演習5.2(1a) |
| 19 | 演習5.2(1b)：Prop 上の同値を証明する | 5.5 / 演習5.2(1b) |
| 20 | 演習5.2(2)：前件肯定を一行で表す | 5.5 / 演習5.2(2) |
| 21 | 演習5.2(3)：前件否定の反例 | 5.5 / 演習5.2(3) |


## 五つの論理同値と古典論理

| 同値 | 左から右 | 右から左 |
|---|---|---|
| `(P → Q) ↔ (¬ P ∨ Q)` | 一般に古典原理が必要 | 不要 |
| `(¬ ¬ P) ↔ P` | 一般に古典原理が必要 | 不要 |
| `¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q)` | 一般に構成的には導出できない | 不要 |
| `¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q)` | 不要 | 不要 |
| `(P ↔ Q) ↔ ((P → Q) ∧ (Q → P))` | 不要 | 不要 |

第4問と第6問では構成的な方向を独立に練習する。完全な同値は第3ワールドの `TextII.impAsOr` と第2ワールドの `TextII.deMorganAnd` にある。第7問は第2ワールドで証明済みの法則を、古典原理が不要であることに着目して復習する。連言の否定の順方向が構成的には一般に導出できないことは、完全な排中律と同じ強さだと主張するものではない。

## 真理値表

| P | Q | P → Q | ¬P ∨ Q | P ∧ (P → Q) | P ↔ Q |
|---|---|---|---|---|---|
| 真 | 真 | 真 | 真 | 真 | 真 |
| 真 | 偽 | 偽 | 偽 | 偽 | 偽 |
| 偽 | 真 | 真 | 真 | 偽 | 偽 |
| 偽 | 偽 | 真 | 真 | 偽 | 真 |

前件肯定：P → Q と P から Q。後件否定：P → Q と ¬Q から ¬P。どちらも構成的に妥当。後件肯定と前件否定は P=偽、Q=真 の行で反例が得られる。

## 各問の導入・模範解答・解説

### 1. 排中律：どちらか一方は成り立つ

恒真式は、命題変数にどのような真理値を割り当てても真になる論理式です。古典論理では P と ¬ P の少なくとも一方が成り立ちます。今回は `classical` を明示し、二つの場合を順に処理します。

```lean
example (P : Prop) : P ∨ ¬ P := by
  classical
  by_cases hp : P
  left
  exact hp
  right
  exact hp
```

この証明は一般の排中律を前提とする古典的な場合分けです。排中律を古典論理なしで証明したわけではありません。既存定理 `Classical.em P` でも示せます。

### 2. 真理値表を計算する：Bool と decide

`Prop` は証明する命題、`Bool` は計算するデータです。`TextII.implicationBool p q` は `!p || q` と定義されています。四つの入力に対する計算結果を、等式という命題として確認します。`decide` は具体的で決定可能なゴールを計算して証明します。

```lean
example : TextII.implicationBool true true = true ∧
    TextII.implicationBool true false = false ∧
    TextII.implicationBool false true = true ∧
    TextII.implicationBool false false = true := by
  constructor
  decide
  constructor
  decide
  constructor
  decide
  decide
```

真理値表の結果は順に真・偽・真・真です。含意が偽になるのは前件が真で後件が偽のときだけです。ここでは Bool の計算結果を確認したのであって、任意の Prop を計算で判定したのではありません。

### 3. 含意は一般には恒真式ではない

すべての P、Q について P → Q が成立するわけではありません。反例となる真理値の組合せを選び、全称命題を否定します。`True.intro` は命題 True の証明です。

```lean
example : ¬ (∀ P Q : Prop, P → Q) := by
  intro h
  apply h True False
  exact True.intro
```

P = True、Q = False を選ぶと、仮定から True → False が得られてしまいます。True の証明を渡して矛盾しました。特定の含意が真であることと、論理式が恒真式であることは異なります。

### 4. 含意と選言：構成的な方向

第3ワールドで `(P → Q) ↔ (¬ P ∨ Q)` を証明しました。今回は右から左の方向だけを取り出し、古典論理が不要な理由を考えます。選言の証明が既にあるので `rcases` で場合分けできます。

```lean
example (P Q : Prop) : (¬ P ∨ Q) → (P → Q) := by
  intro h hp
  rcases h with hnp | hq
  exfalso
  apply hnp
  exact hp
  exact hq
```

与えられた選言からの分岐には一般の排中律は不要です。逆の方向は任意の P について一般に古典論理を使います。両方向をまとめた定理は `TextII.impAsOr` です。

### 5. 二重否定の除去と導入

¬ ¬ P は (¬ P) → False です。古典論理では P と同値ですが、二方向で使う論理は異なります。順方向では背理法を、逆方向では否定の定義を使います。

```lean
example (P : Prop) : (¬ ¬ P) ↔ P := by
  classical
  constructor
  intro h
  by_contra hp
  exact h hp
  intro hp hnp
  exact hnp hp
```

¬¬P → P は一般に古典論理を使います。一方、P → ¬¬P は否定の定義だけで証明できます。この差を後の公理確認でも比較します。

### 6. De Morganの法則：連言の否定と古典論理

連言の否定の同値は第2ワールドで証明しました。ここでは構成的な逆方向を取り出します。どちらかの否定が成立しているなら、両方が成立することはあり得ません。

```lean
example (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  intro h hpq
  rcases hpq with ⟨hp, hq⟩
  rcases h with hnp | hnq
  exact hnp hp
  exact hnq hq
```

この方向は排中律を使わずに証明できます。一般の逆向き（¬(P ∧ Q) から ¬P ∨ ¬Q）には構成的論理にない原理が必要です。第2ワールドの `TextII.deMorganAnd` と比較しましょう。

### 7. De Morganの法則：選言の否定

第2ワールドの法則を復習します。今回は証明済みの `TextII.deMorganOr` を呼ぶだけでなく、両方向に一般の排中律が不要なことを自分の証明で確かめましょう。

```lean
example (P Q : Prop) : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  intro h
  constructor
  intro hp
  apply h
  left
  exact hp
  intro hq
  apply h
  right
  exact hq
  intro h hpq
  rcases hpq with hp | hq
  exact h.1 hp
  exact h.2 hq
```

選言を作るには片方で十分です。選言の否定からは両方の否定が従います。逆方向は既に与えられた選言を分解するだけです。`by_cases` や古典的な背理法はどちらの方向にも不要でした。

### 8. 同値と双方向の含意：証明項で組み立てる

同値と連言は違う論理記号ですが、ともに二つの情報を持ちます。同値からは `.mp` と `.mpr`、連言からは `.1` と `.2` を取り出せます。今回は角括弧ではなく山括弧の無名コンストラクタ `⟨ , ⟩` を使い、二つの証明を組み立てます。

```lean
example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  constructor
  intro h
  exact ⟨h.mp, h.mpr⟩
  intro h
  exact ⟨h.1, h.2⟩
```

この同値は一般の排中律を使わず証明できます。`h.mp` と `h.mpr` はタクティクではなく、同値の証明から一方向を取り出す記法です。

### 9. 前件肯定：後ろ向き推論

前件肯定（modus ponens）は、P と P → Q から Q を導く正しい推論です。ゴールから逆向きに、どの前提があれば結論が得られるか考えます。

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq
  exact hp
```

数学の推論の向きは P から Q です。`apply` によるゴールの変化は逆向きの Q から P です。これは後ろ向き推論です。

### 10. 前件肯定：前向き推論

第9問と同じ命題を、あえて別の方法で解きます。`apply hpq at hp` は仮定 hp に含意 hpq を適用します。この単純な例では hp : P が hp : Q に置き換わり、ゴール Q は変わりません。

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq at hp
  exact hp
```

`apply ... at` は仮定から結論へ進む前向き推論です。前の問題とゴール・仮定の変化を比較してください。元の P の証明を後でも使う場合は次の問題の `have` が適切です。

### 11. 前件肯定：have で元の仮定も残す

今回は結論 Q だけでなく、もともとの P の証明も必要です。`have` を使い、新しい仮定 hq を得た後も hp を残します。`hpq hp` は含意の証明に前件の証明を渡して得られる後件の証明です。

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : P ∧ Q := by
  have hq : Q := hpq hp
  constructor
  exact hp
  exact hq
```

`have` で新しい事実を追加すると、元の仮定 hp を保持できます。ゲームではネストした `by` を使わず、既存の証明から hq を直接作りました。

### 12. 前件肯定を恒真式として表す

二つの前提 A と A′ から B を導く推論の妥当性は、古典命題論理では (A ∧ A′) → B が恒真であることと対応します。前件肯定そのものを一つの命題として証明しましょう。

```lean
example (P Q : Prop) : (P ∧ (P → Q)) → Q := by
  intro h
  rcases h with ⟨hp, hpq⟩
  exact hpq hp
```

二つの仮定を別々に与える場合と、連言にまとめて仮定する場合は同じ情報を使っています。これは真理値表で確認できる妥当性を形式的な導出として示したものです。

### 13. 後件否定：対偶による推論

後件否定（modus tollens）は P → Q と ¬ Q から ¬ P を導く推論です。ゴールは否定なので P を仮定し False を示します。一般の古典的背理法を使う必要はありません。

```lean
example (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  intro hp
  apply hnq
  apply hpq
  exact hp
```

ゴールは ¬ P →（intro 後）False →（apply hnq 後）Q →（apply hpq 後）P と変化します。最後の P は仮定から得られます。前件肯定と否定の定義の組合せです。

### 14. 誤った推論：後件肯定の反例

P → Q と Q から P を導く後件肯定は、一般には妥当ではありません。例えば n=6 は偶数ですが4の倍数ではありません。真理値 P=偽、Q=真 を代入して形式的に反例を示します。

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  intro h
  have hpq : False → True := fun _ => True.intro
  exact h False True hpq True.intro
```

False → True と True はともに成立しているのに、結論 False は成立しません。元の命題が真でも逆が真とは限らないことと同じ構造です。

### 15. 具体的な証人を与える存在証明

構成的な存在証明では条件を満たす具体的な対象を示します。整数の中から x+1=3 を満たす候補を自分で選び、その候補を検証します。

```lean
example : ∃ x : ℤ, x + 1 = 3 := by
  refine ⟨2, ?_⟩
  norm_num
```

証人 2 が明示され、2+1=3 が確認できました。存在が証明されたことと、具体的な証人が提示されたことを意識しましょう。

### 16. 場合分けによる存在証明の論理構造

正の無理数 a と無理数 b で a^b が有理数になる組があるという例では、t=(√2)^√2 が有理数か否かで候補を変えます。この問題はその論理構造だけを抽象化しています。P が真なら u、偽なら v が条件 R を満たします。実数乗の定理そのものはここでは形式化しません。

```lean
example {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  classical
  by_cases hp : P
  exact ⟨u, hu hp⟩
  exact ⟨v, hv hp⟩
```

P の真偽を実際に計算できなくても、古典論理で二つの場合を尽くせば存在を証明できます。この証明は具体的な一方の候補を計算で選んだことを意味しません。

### 17. 決定可能性が与えられた命題の排中律

`[Decidable P]` は P の決定可能性が型クラスの仮定として与えられていることを意味します。今回は `classical` を使わず、この仮定で場合分けします。決定可能性があることが常に実行可能な計算方法を意味するわけではありません。

```lean
example (P : Prop) [Decidable P] : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp
```

第1問は任意の P に対して古典論理を用いました。この問題では決定可能性が仮定されています。与えられた Decidable P が非計算的な場合もあるため、決定可能性という型と実際に計算できる手続きを区別します。

### 18. 演習5.2(1a)：真理値表で同値を確認する

`TextII.implicationTable p q` は `if p then q else true` と定義されています。第2問の `!p || q` と、任意の Bool の入力で一致することを示しましょう。Bool は false と true の二つのコンストラクタを持つため、`cases` で全場合を調べられます。

```lean
example (p q : Bool) : TextII.implicationTable p q = (!p || q) := by
  cases p
  cases q
  decide
  decide
  cases q
  decide
  decide
```

二つの Bool に対して四通りをすべて調べました。`decide` で個別の等式を証明しています。これは真理値表の確認であり、次の問題の任意の Prop に対する証明とは区別されます。

### 19. 演習5.2(1b)：Prop 上の同値を証明する

前問では Bool による真理値表を確認しました。ここでは任意の命題 P、Q について同値の証明を与えます。第3ワールドで証明した `TextII.impAsOr P Q` を再利用してみましょう。

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  exact TextII.impAsOr P Q
```

Bool の等式の計算と Prop の同値の証明は別の操作です。この同値の順方向には一般に古典論理が必要です。第4問の逆方向の証明と比較してください。

### 20. 演習5.2(2)：前件肯定を一行で表す

真理値表では P と P → Q がともに真となる行は P と Q が真の場合だけです。第9・10問と同じ命題を、今回は証明項を直接渡して証明しましょう。

```lean
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  exact hpq hp
```

`hpq hp` は Q の証明を表します。`apply hpq; exact hp`、`apply hpq at hp; exact hp`、`exact hpq hp` はこの例では同じ前件肯定を実行します。前二者はゴールや仮定を変化させ、最後は完成した証明を直接渡します。

### 21. 演習5.2(3)：前件否定の反例

P → Q と ¬P から ¬Q を導く前件否定は一般には誤りです。真理値表で P=偽、Q=真 の行を考えます。前提は両方真ですが結論 ¬Q は偽です。Lean では `¬ False` は `False → False` と定義上同じです。

```lean
example : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  intro h
  have hpq : False → True := fun _ => True.intro
  have hnp : ¬ False := fun hf => hf
  exact h False True hpq hnp True.intro
```

後件肯定と前件否定は一般の推論規則としては妥当ではありません。特定の命題の逆や裏が成り立つことまで否定しているわけではありません。これで論理の章の学習は終了です。次は集合と要素へ進みます。

## VS Code / WSL2での補足

`#eval` と `#print axioms` は Lean のトップレベルコマンドなので、ゲームの証明入力欄ではなく `Test/World05Axioms.lean` を使う。

```bash
lake env lean Test/World05Axioms.lean
```

前件肯定・後件否定、一般の排中律・二重否定除去、決定可能性を仮定した排中律の依存公理を比較する。実際の出力を見て確認すること。`#print axioms` は Lean が報告する公理の依存関係を示し、証明の計算可能性を直接判定する機能ではない。

### 確認テスト（ゲーム外）

1. 恒真式とは何か。
2. P と P → Q から Q を導く推論の名称は何か。
3. ゴール Q で apply hpq を使うとどうなるか。
4. 仮定 hp : P に apply hpq at hp を使うとどうなるか。
5. P → Q と ¬Q から何が導けるか。
6. ゴール ¬P で intro hp を使うと何が起こるか。
7. 後件肯定の反例となる真理値は何か。
8. 連言の否定と選言の否定の同値のうち、両方向とも一般の排中律を必要としないのはどちらか。

解答：1. どの真理値割当てでも真の論理式。2. 前件肯定。3. ゴールが P になる。4. この単純な例では hp : Q に変わる。5. ¬P。6. hp : P を導入しゴールが False になる。7. P=偽、Q=真。8. 選言の否定。

## 検証範囲

静的チェックはファイル番号、ワールド依存、ヒントと証明の対応、登録済みタクティク・定理・定義、および模範解答の一致を確認する。Lean の型検査、GameServer の実際の動作、ヒント表示は別途確認が必要。
