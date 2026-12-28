# TextII　Lean 4で学ぶ集合・論理・数学基礎

数学科に入ったばかりの人が、論理記号の読み方から集合論の証明までを一手ずつ学ぶ日本語のゲームです。全29回・996問です。[TextI](https://github.com/secondcart/TextI) での証明練習を前提に、基本操作は最初の回から復習します。教科書を別に用意する必要はありません。

[ゲームを開く](https://adam.math.hhu.de/g/secondcart/textii)　｜　[学習ルートと復習の目安](docs/curriculum.md)　｜　[開発・検証用のファイル](#開発と検証)

## 使い方

まず `⊢` の右を読んで、いま何を示せばよいか考えます。方針は Chat に表示されます。入力方法を確認したいときは **Next hint** を押してください。Typewriter にはバッククォートを除いた一行を入力し、Execute で実行します。ゴールが複数あるときは、上から順番に解きます。

例えば整数を表す二組の関係であれば、最初のヒントで「交差和の等式に直す」という方針を読みます。そのあとで `rw [TextII.intRel_iff] at h` という入力例を開けます。仮定に別の名前を付けた場合は、画面の名前を確認してください。

途中で `have` を使って分かったことに名前を付けても、多くの場面でヒントを読めます。例えば第21回第8問で `intro hf` のあとに `have hpre := hf (TextII.cantorDiagonal f)` と入力すると、次のヒントで `hpre` から対角集合の原像を取り出す方法を確認できます。仮定の数で手順を区別する箇所では、別の仮定を追加するとヒントが出ないことがあります。そのときは直前の行に戻るか、自分の証明を進めてください。

## 学習範囲

第9回のあとに関係と写像の二つの道に分かれます。第11回と第14回まで終えたら第16回へ進めます。第18回からは第19回の可算集合と第21回の Cantor の定理を独立に選べます。前提回が複数あるときはそのすべてが必要です。第20回を終えたら第29回の発展演習に進めます。第28回の基本演習は、第26・27回を終えてから取り組む総合復習です。

第21回を開くために必要なのは計455問です。第20回に進む人は、[三進級数とその評価](docs/series.md) も利用できます。

地図で回名が重なるときは、[学習ルートの回番号](docs/curriculum.md#各回と前提) を選ぶと、公開ゲームの各回の導入を開けます。下の表のリンク先には問題と、折りたたんだ解説・模範解答があります。解答は公開しているため、授業では先にゲームで解いてから開く使い方を勧めます。

| 回 | テーマ | 問題数 | 直前の前提回 | 学習目標 |
|--:|:--|--:|:--|:--|
| 1 | [命題と真理値](docs/world01.md) | 16 | なし | 真偽を問える式と、変数を代入して命題を作る式を区別する |
| 2 | [否定・連言・選言](docs/world02.md) | 16 | 1 | 否定・連言・選言を組み立て、仮定から必要な情報を取り出す |
| 3 | [含意と同値](docs/world03.md) | 17 | 2 | 逆・裏・対偶・否定を区別し、必要条件と十分条件を使い分ける |
| 4 | [量化記号](docs/world04.md) | 25 | 3 | 量化の順序から証人の選び方を判断し、否定文を日本語で説明する |
| 5 | [恒真式と推論](docs/world05.md) | 21 | 4 | 推論の妥当性を証明と反例で調べ、場合分けの根拠を説明する |
| 6 | [集合と要素](docs/world06.md) | 24 | 5 | 所属・包含・集合の等号を論理式に直す |
| 7 | [集合演算](docs/world07.md) | 20 | 6 | 和集合や共通部分の等式を元ごとの推論で証明する |
| 8 | [集合族と添字](docs/world08.md) | 27 | 7 | 添字付きの和と共通部分を存在と全称で読み分ける |
| 9 | [冪集合と直積](docs/world09.md) | 29 | 8 | 部分集合を一つの元として扱い、順序対から直積を調べる |
| 10 | [二項関係](docs/world10.md) | 29 | 9 | 反射性・対称性・反対称性・推移性を例で判定する |
| 11 | [同値関係と商集合](docs/world11.md) | 33 | 10 | 同値類の一致を証明し、分割と商集合の関係を説明する |
| 12 | [順序関係](docs/world12.md) | 41 | 10 | 最大元と極大元、上界と上限を区別する |
| 13 | [写像](docs/world13.md) | 34 | 9 | 定義域・終域を指定し、関数の等号や合成を示す |
| 14 | [単射・全射・全単射](docs/world14.md) | 32 | 13 | 単射・全射と逆写像の関係を証明する |
| 15 | [像と逆像](docs/world15.md) | 38 | 12・14 | 集合演算と像・逆像の関係を調べ、等号の条件を見つける |
| 16 | [写像の合成と商集合](docs/world16.md) | 34 | 11・14 | 合成の性質を確かめ、代表元によらない写像を商上に作る |
| 17 | [有限集合と無限集合](docs/world17.md) | 45 | 16 | 元の数の一意性を帰納法で証明し、無限集合と比較する |
| 18 | [濃度と全単射](docs/world18.md) | 53 | 17 | 両向きの単射から全単射を作る Schröder–Bernstein の定理を証明する |
| 19 | [可算集合](docs/world19.md) | 56 | 18 | 整数・自然数の組・有理数に番号を付ける |
| 20 | [非可算集合](docs/world20.md) | 44 | 19 | 対角線論法と三進級数による単射から実数の非可算性を導く |
| 21 | [Cantorの定理](docs/world21.md) | 33 | 18 | 対角集合を作り、冪集合の濃度が真に大きいことを示す |
| 22 | [素朴な集合論の限界](docs/world22.md) | 27 | 21 | Russell の逆理と、集合形成の範囲を限る意味を説明する |
| 23 | [ZFCの公理を眺める](docs/world23.md) | 35 | 22 | 集合論の公理を仮定として明示し、どの結論に必要かを調べる |
| 24 | [選択公理](docs/world24.md) | 42 | 19 | 選択関数を作り、鎖の上界から極大元の存在を導く |
| 25 | [自然数を集合から作る](docs/world25.md) | 44 | 23 | 最小の帰納的集合から数学的帰納法を導く |
| 26 | [整数・有理数・実数の構成](docs/world26.md) | 66 | 15・20・25 | 代表元の取り替えを検証し、Cauchy 列と切断で実数を考える |
| 27 | [構造として数学を見る](docs/world27.md) | 39 | 12・19 | 同じ濃度の集合で、加法や順序まで保存できるかを調べる |
| 28 | [基本演習](docs/world28.md) | 39 | 26・27 | 集合・写像・可算性・数の構成・同型の証明方法を選び直す |
| 29 | [発展演習：可算性と濃度](docs/world29.md) | 37 | 20 | 商型から像への全単射や実数平面と実数直線の等濃性を証明する |

## 開発と検証

[全29回の横断改訂](REVIEW_CHANGES.md#全29回の横断改訂) では、問題の参照先を番号で示し、定義と定理の説明を式から読めるようにしました。進路を選ぶときは、[第9回のまとめ](docs/world09.md) と [第14回のまとめ](docs/world14.md) で、各回の最後の解説を開いてください。

[第1回の改訂](REVIEW_CHANGES.md#第1回の改訂) では、第13問に全称仮定を使う手順を加えました。第10問の別解などを試すには、[第1回の補助教材](Test/World01Supplement.lean) を開いてください。

[第2回の改訂](REVIEW_CHANGES.md#第2回の改訂) では、連言の否定に関する反例と、De Morgan の法則を使う整除の問題を加えました。第12〜16問の紙の課題と解答例は [第2回の解説](docs/world02.md) に、排中律に関する補足は [第2回の補助教材](Test/World02Supplement.lean) にあります。

第2回第6問で仕組みを確かめた排中律を、[第5回](docs/world05.md) 第1問でパースの法則の証明に使います。[第5回の補助教材](Test/World05Axioms.lean) には、パースの法則から排中律を導く証明もあります。

[第3回の改訂](REVIEW_CHANGES.md#第3回の改訂) では、二つの同値をつなぐ問題と、含意の裏を反例で調べる問題を入れました。[解説](docs/world03.md) では紙の課題6件の解答例を個別に開けます。[補助教材](Test/World03Supplement.lean) には別の整数を使った反例もあります。

[第4回の改訂](REVIEW_CHANGES.md#第4回の改訂) では、全体集合を使って型全体の量化を扱います。画面の `↑n` と入力時の `n.val` の対応は第22・23問で確認できます。[解説](docs/world04.md) に紙の課題3件と解答例、[補助教材](Test/World04Supplement.lean) に別解と収束条件の境界例を収めました。

[第5回の改訂](REVIEW_CHANGES.md#第5回の改訂) では、`by_cases` が使う根拠と、真理値表で反例を探す方法を説明します。[第5回の解説](docs/world05.md) には第14・16・21問の紙の課題と解答例があります。第20問では二つの含意をつないで前向きに推論します。

[第6回の改訂](REVIEW_CHANGES.md#第6回の改訂) では、列挙した集合の所属を等号の選言に直し、非所属はすべての候補を排除して示します。第16問で `TextII.Obj.single x` と `x.single` の関係を説明し、ゲームのゴールでは前置の形にそろえています。[解説](docs/world06.md) に紙の課題3件と解答例、[補助教材](Test/World06Supplement.lean) に因数分解の証明や型エラーの確認を収めました。

[第7回の改訂](REVIEW_CHANGES.md#第7回の改訂) では、所属条件を論理式に直して集合の等式を示します。第19問は二度に分けて集合を除く等式、第20問は二つの De Morgan の法則を組み合わせる等式です。[解説](docs/world07.md) に紙の課題3件と解答例、[補助教材](Test/World07Calc.lean) に別解と公理の確認を収めました。

[第8回の改訂](REVIEW_CHANGES.md#第8回の改訂) では、正の添字の値を実数に移す二段階の型変換と、集合族を作る `fun` の読み方を説明します。第20・22・24問は既習のタクティクで証明する形に整理しました。第7回の括弧表示と定理解禁も調整しています。[解説](docs/world08.md) に紙の課題3件と解答例、[補助教材](Test/World08Supplement.lean) に表示の回帰テスト、具体例と公理の確認を収めました。第23問では関数を添字に適用したゴールの読み方も説明しています。

[第9回の改訂](REVIEW_CHANGES.md#第9回の改訂) では、具体的な列挙と自動判定を中心にした問題を、所属条件の証明と一般の有限集合の要素数の公式を使う演習に改めました。[解説](docs/world09.md) に紙の課題4件と解答例、[補助教材](Test/World09Supplement.lean) に列挙、表示と公式を使う証明を収めました。第21・24問では所属の証明を一手ずつ練習できるよう、通常のゲームルールで `decide` を制限します。

[第10回の改訂](REVIEW_CHANGES.md#第10回の改訂) では、二項関係の性質を調べるための証人や反例を自分で選べるよう、表示ヒントを問いかけにしました。**Next hint** で入力例を一つ確認できます。[解説](docs/world10.md) には第15・21・28問の紙の課題と解答例、[補助教材](Test/World10Supplement.lean) にはその内容を Lean で確かめる例があります。入力例と違う証人や反例を選ぶと、その後のヒントが表示されないことがあります。

[第11回の改訂](REVIEW_CHANGES.md#第11回の改訂) では、同値関係の三つの条件を `intro` で順に示し、商の元の等号 `⟦a⟧ = ⟦b⟧` と代表元の関係 `a ≈ b` を行き来する手順を説明しました。[解説](docs/world11.md) には第3・16・25・30問の紙の課題と解答例、[補助教材](Test/World11Supplement.lean) には分割の具体例や別解があります。

[第12回の改訂](REVIEW_CHANGES.md#第12回の改訂) では、三つの真部分集合で同じ証明を繰り返していた第14〜16問を、極大元が最大元とは限らない理由を調べる三問に改めました。**第15・16問は命題を変更しました。** [解説](docs/world12.md) に第16・28・32・41問の紙の課題と解答例があり、[ハッセ図](docs/world12-hasse.svg) と [補助教材](Test/World12Supplement.lean) でも確かめられます。

[第13回の改訂](REVIEW_CHANGES.md#第13回の改訂) では、写像の定義・定理34項目に対応する式と使い方を載せ、`funext` と `congrFun` の向きを比べられるようにしました。[解説](docs/world13.md) の第7・13・24・31問には紙の課題と解答例があります。[補助教材](Test/World13Supplement.lean) で表の値や反例を確認できます。

[第14回の改訂](REVIEW_CHANGES.md#第14回の改訂) では、定義と定理43項目の冒頭に式を載せました。`Classical.choose` で元を選ぶことと、`Classical.choose_spec` でその性質を確かめることを区別します。[解説](docs/world14.md) の第10・15・25・31問には紙の課題と解答例があります。[補助教材](Test/World14Supplement.lean) では、3 元集合から 2 元集合に単射が存在しないことや、非負実数上の平方根が平方写像の両側の逆写像になることを確認できます。

[第15回の改訂](REVIEW_CHANGES.md#第15回の改訂) では、**第6・11・12問の命題を変更しました。** 集合の包含を像と逆像で読み替え、その結果を平方写像に使います。[解説](docs/world15.md) には第17・24・31・37問の紙の課題、[逆像の数直線](docs/world15-preimages.svg) と解答例があります。[補助教材](Test/World15Supplement.lean) では、すべての集合で往復すると元に戻ることが、出発点に応じて単射性または全射性と同値になる理由を確認できます。

[第16回の改訂](REVIEW_CHANGES.md#第16回の改訂) では、**第14問の命題を変更しました。** 第13問で学んだ商型の計算規則を使い、代表元を替えても出力が一致する理由を確かめます。[解説](docs/world16.md) には第10・26・34問の紙の課題と解答例があり、[合成の図](docs/world16-composition.svg) と [補助教材](Test/World16Supplement.lean) でも確認できます。

[第17回の改訂](REVIEW_CHANGES.md#第17回の改訂) では、**第33問を、正の偶数から漏れる元を自分で選ぶ問題に変更しました。** 第34問では選んだ元の性質だけを使います。[解説](docs/world17.md) の第16・36・45問で鳩の巣原理、ヒルベルトのホテル、有限集合の自己全射を紙でも考えられます。[補助教材](Test/World17Supplement.lean) には3題の証明、第33問の別解、公理への依存の確認を収録しました。

[第18回の改訂](REVIEW_CHANGES.md#第18回の改訂) では、**半開区間に右端を加えても濃度が変わらないのはなぜか**を、Schröder–Bernstein の定理から考えます。[第26・36・53問の紙の課題と解答例](docs/world18.md) では、[区間の図](docs/world18-interval.svg) を使った計算や、正の自然数と整数を直接結ぶ全単射も扱います。[補助教材](Test/World18Supplement.lean) で計算と公理への依存を確かめられます。全996問の模範解答は計4,294手です。

[第19回の改訂](REVIEW_CHANGES.md#第19回の改訂) では、**数直線のどの二点の間にもある有理数を、どうやって一列に並べるか**を考えます。[第17・30・56問の紙の課題](docs/world19.md) で整数の番号、[対角線をたどる順番](docs/world19-diagonals.svg)、分母ごとに列挙を選ぶ場合と共通の規則を使う場合を比べます。[補助教材](Test/World19Supplement.lean) で番号を整数に戻す式を実行できます。

[第20回の改訂](REVIEW_CHANGES.md#第20回の改訂) では、**どんな表からも漏れる列をどう作るか**を考えます。[第8・30・44問の紙の課題](docs/world20.md) と、[対角成分の反転](docs/world20-diagonal.svg)・[二進と三進で異なる区間の境界](docs/world20-intervals.svg) の図を用意しました。[補助教材](Test/World20Supplement.lean) では、対角列、三進級数の値、冪集合の濃度を Lean で確かめられます。

[第21回の改訂](REVIEW_CHANGES.md#第21回の改訂) では、どんな表からも漏れる部分集合を [対角成分の図](docs/world21-diagonal.svg) で調べます。[第8・28・33問の紙の課題](docs/world21.md) には解答例があります。[補助教材](Test/World21Supplement.lean) では、冪集合から元の型への単射を、復号写像を使わず直接否定する方法も試せます。

[第22回の改訂](REVIEW_CHANGES.md#第22回の改訂) では、「自分自身に属さない」という条件を、すべての対象に使う場合と、すでにある集合の中で使う場合とで比べます。[第12・21・26問の紙の課題](docs/world22.md)、[二つの範囲の比較図](docs/world22-membership.svg)、[Lean の補助教材](Test/World22Supplement.lean) を用意しました。

[第23回の改訂](REVIEW_CHANGES.md#第23回の改訂) では、空集合を例に、どの仮定で存在が分かり、どの仮定で一意性が分かるかを調べます。[第10・23・35問の紙の課題](docs/world23.md)、[後者を取る操作の図](docs/world23-successor.svg)、[選択を使う証明と使わない証明](Test/World23Supplement.lean) を用意しました。

[第24回の改訂](REVIEW_CHANGES.md#第24回の改訂) では、帰納法で選べる場合、規則で選べる場合、Zorn の補題を使う場合を比べます。[第12・22・32・42問の紙の課題](docs/world24.md)、[三元集合の真部分集合の図](docs/world24-maximal.svg)、[最小元の一意性と公理の確認](Test/World24Supplement.lean) を用意しました。

[第25回の改訂](REVIEW_CHANGES.md#第25回の改訂) では、最小の帰納的集合から帰納法を導く過程と、再帰で加法を定める過程を追います。[第7・20・44問の紙の課題](docs/world25.md)、[出発点の異なる二つの例の図](docs/world25-omega.svg)、[Lean での検算](Test/World25Supplement.lean) もあります。

[第26回の改訂](REVIEW_CHANGES.md#第26回の改訂) では、組・数列・切断で数を表します。[第8・25・44・63問の紙の課題と解答例](docs/world26.md)、[同じ差を表す格子点の図](docs/world26-lattice.svg)、[Lean での検算](Test/World26Supplement.lean) を用意しました。

[第27回の改訂](REVIEW_CHANGES.md#第27回の改訂) では、順序や演算を保つ全単射を調べます。[第8・16・30・35問の紙の課題と解答例](docs/world27.md)、[二つの半順序のハッセ図](docs/world27-orders.svg)、[Lean での検算](Test/World27Supplement.lean) を用意しました。第26回第34問では、定数列について Cauchy 条件を示してから、次の問題でその証明と数列を組にします。

[第28回の改訂](REVIEW_CHANGES.md#第28回の改訂) では、どの集合を選べば写像の性質が分かるか、番号から入力をどう復元するかを練習します。[第11・20・29問の紙の課題と解答例](docs/world28.md)、[有限ビット列の復号の図](docs/world28-binary-code.svg)、[符号化の全射性の証明](Test/World28Supplement.lean) を用意しました。

[第29回の改訂](REVIEW_CHANGES.md#第29回の改訂) では、商集合と像の全単射を一般の条件から導き直し、平面と直線の濃度を比べます。[第5・23・31・37問の紙の課題と解答例](docs/world29.md)、[比較列を交互に並べる図](docs/world29-plane.svg)、[有限部分集合を自然数に対応させる証明](Test/World29Supplement.lean) を用意しました。

2026年12月17日に公開した [`380cdd0`](https://github.com/secondcart/TextII/commit/380cdd0b452fa2f77f6bcd393755061c5a6764a1) では、ローカルの `lake build`、`lake build GameServer`、全996問の模範解答と補助教材22ファイルの型検査が通りました。GameServer で全4,188手を照合し、仮定を一つ増やした3,588手も検査しました。公開後の表記修正、ブラウザで試した別解、[GitHub Actions 第34回](https://github.com/secondcart/TextII/actions/runs/49931328554) とサーバーへの公開記録は [改訂内容](REVIEW_CHANGES.md) にまとめています。

Lean 4.36.0、GameServer v4.36.0 と `lake-manifest.json` の依存関係を使います。WSL2 では Linux 側のホームディレクトリで作業できます。初回は mathlib のキャッシュを取得します。

```bash
python3 scripts/check_project.py
lake exe cache get
lake build
lake env lean Test/ModelSolutions.lean
lake env lean Test/World01Supplement.lean
lake env lean Test/World02Supplement.lean
lake env lean Test/World03Supplement.lean
lake env lean Test/World04Supplement.lean
lake env lean Test/World05Axioms.lean
lake env lean Test/World06Supplement.lean
lake env lean Test/World07Calc.lean
lake env lean Test/World08Supplement.lean
lake env lean Test/World09Supplement.lean
lake env lean Test/World10Supplement.lean
lake env lean Test/World11Supplement.lean
lake env lean Test/World12Supplement.lean
lake env lean Test/World13Supplement.lean
lake env lean Test/World14Supplement.lean
lake env lean Test/World15Supplement.lean
lake env lean Test/World16Supplement.lean
lake env lean Test/World17Supplement.lean
lake env lean Test/World18Supplement.lean
lake env lean Test/World19Supplement.lean
lake env lean Test/World20Supplement.lean
lake env lean Test/World21Supplement.lean
lake env lean Test/World22Supplement.lean
lake env lean Test/World23Supplement.lean
lake env lean Test/World24Supplement.lean
lake env lean Test/World25Supplement.lean
lake env lean Test/World26Supplement.lean
lake env lean Test/World27Supplement.lean
lake env lean Test/World28Supplement.lean
lake env lean Test/World29Supplement.lean
lake build GameServer
python3 scripts/check_hints.py
python3 scripts/patch_gamedata_compat.py
```

- `scripts/check_project.py` は全回の import、分岐ごとの解禁、各回の解説ページと導入・模範解答・まとめの一致、Lean の名前のコード表示、二段ヒントの形式、`Branch` と通常の証明の合流点、連続する同文ヒントの有無を確認します。Git 管理中のパスにコロンが残っていれば停止します。
- 全29回を通して、問題名と導入の冒頭の重複、曖昧な参照、定型句、導入と最初のヒントの重複を調べます。各回のまとめ、分岐先、紙の課題と解答例も照合します。インベントリへの別の問題の導入文の流用は検査で止め、同じ定理の導入などとの重複は `REVIEW` に表示します。`python3 scripts/check_project.py --list-reuse` で項目名も確認できます。
- 定義・定理の説明では、最初の行に型や等式をバッククォートで囲んで載せます。全回と共通項目でこの書式を必須にしました。`python3 scripts/check_project.py --list-missing-formulas` で該当する項目名を確認できます。`--strict-formulas` を省いても同じ検査を行います。式の数学的な内容や型は、別途 Lean で確かめてください。
- `Test/ModelSolutions.lean` で全問の解答を通常の Lean に通します。各回の `Game/Topics` には、次の問題で使う補題の証明と定義が入っています。
- `scripts/check_hints.py` はビルド後に実行します。ゲームデータの経路・件数・言語、ゲームの紹介文、各回と各問の表示文、定義・定理の説明をソースと照合します。各問で解放される項目と、前提の回から引き継ぐ項目、個別に使用を制限した定理とタクティクも確認します。GameServer のヒント検索で模範解答の各段階に方針と正しい一行が一つずつ返ることを検査します。`have` を追加した例や、別の仮定名で `rcases` を使う例も検査します。ブラウザでのレイアウトやキー操作は対象外です。
- `scripts/patch_gamedata_compat.py` は配布用 JSON に旧形式の `lemmas` 欄を補います。
- 教材の言語は `Game.lean` の `Languages` と `.i18n/config.json` の `sourceLang` で日本語を指定します。ゲーム本体の操作名は表示環境により英語のままの場合があります。

メモリ使用量を抑えたい場合は、ビルド前に `export LEAN_NUM_THREADS=2` を実行して同時処理数を減らせます。依存関係を更新する場合を除き、同梱したマニフェストを使ってください。

### GameServer を更新するときの確認

[第13回第15問](Game/Levels/Maps/L15_AbsSqrt.lean) では、`Eq.symm` を解放したうえで `GameServer.modifyCurLevel` を使い、末尾の名前 `symm` を `theorems.new` と `theorems.hidden` の両方に追加しています。現在の GameServer は `(…).symm` の末尾も個別に検査するためです。これで従来の入力が使え、定理一覧には `Eq.symm` だけが表示されます。

この処理は GameServer 内部のレベルデータに依存します。更新後は `python3 scripts/check_hints.py` を実行し、第15問で `funext x` に続けて `exact (Real.sqrt_sq_eq_abs x).symm` が通ることと、一覧に単独の `symm` が出ないことを確認してください。

## GitHub Actions と配布

`main` への push または手動実行で [build-and-deploy](.github/workflows/build.yml) が動きます。静的検査、ゲームと GameServer のビルド、全解答の型検査、互換処理を経た `game.zip` が `build-for-server-import` に入ります。上記のヒント検索テストはローカルで追加実行できます。配布先の設定は [Lean Game Server のインポート画面](https://adam.math.hhu.de/import) で確認できます。ソース一式とサーバー用のビルド成果物は区別してください。
