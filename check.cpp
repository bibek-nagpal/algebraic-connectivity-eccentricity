// Numerical check of the eccentricity bound on algebraic connectivity.
//
// Input:  connected graphs in graph6 format, one per line (n <= 30), e.g. from `geng -cq 7`.
// Output: one summary line, plus a line for every failure. The exit status is 0 if nothing failed.
//
// For each graph it checks, in double precision with the tolerances below, that
//   1. lambda_2 >= f_n(k), where k = |D(G)|/2;
//   2. if D(G) is nonempty, equality holds exactly for the graphs in the classes E(k, r);
//   3. if lambda_2 < 1, the main intermediate inequalities of the proof hold for one computed
//      eigenvector and for its negative.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using std::vector;

const double EQ_TOL = 1e-9;    // equality and violation of the bound
const double STEP_TOL = 1e-7;  // inequalities inside the proof

struct Graph {
  int n;
  vector<unsigned> adj;  // neighbourhoods as bit masks
  bool edge(int i, int j) const { return adj[i] >> j & 1; }
};

Graph parseGraph6(const std::string& s) {
  Graph g;
  g.n = s[0] - 63;
  g.adj.assign(g.n, 0);
  int bit = 0;
  for (int j = 1; j < g.n; j++)
    for (int i = 0; i < j; i++, bit++)
      if ((s[1 + bit / 6] - 63) >> (5 - bit % 6) & 1) {
        g.adj[i] |= 1u << j;
        g.adj[j] |= 1u << i;
      }
  return g;
}

// Cyclic Jacobi method. Column j of v is an eigenvector for w[j].
void eigen(vector<vector<double>> a, vector<double>& w, vector<vector<double>>& v) {
  int n = a.size();
  v.assign(n, vector<double>(n, 0));
  for (int i = 0; i < n; i++) v[i][i] = 1;
  for (int sweep = 0; sweep < 60; sweep++) {
    double off = 0;
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++) off += a[i][j] * a[i][j];
    if (off < 1e-26) break;
    for (int p = 0; p < n; p++)
      for (int q = p + 1; q < n; q++) {
        if (std::fabs(a[p][q]) < 1e-300) continue;
        double theta = (a[q][q] - a[p][p]) / (2 * a[p][q]);
        double t = (theta >= 0 ? 1 : -1) / (std::fabs(theta) + std::sqrt(theta * theta + 1));
        double c = 1 / std::sqrt(t * t + 1), s = t * c;
        auto rotate = [&](double& x, double& y) {
          double x0 = x, y0 = y;
          x = c * x0 - s * y0;
          y = s * x0 + c * y0;
        };
        for (int k = 0; k < n; k++) rotate(a[k][p], a[k][q]);
        for (int k = 0; k < n; k++) rotate(a[p][k], a[q][k]);
        for (int k = 0; k < n; k++) rotate(v[k][p], v[k][q]);
      }
  }
  w.resize(n);
  for (int i = 0; i < n; i++) w[i] = a[i][i];
}

// Is G in some class E(k, r)? Tries every edge ab as the pair of centres.
bool isExtremal(const Graph& g) {
  for (int a = 0; a < g.n; a++)
    for (int b = 0; b < a; b++) {
      if (!g.edge(a, b)) continue;
      unsigned A = 0, B = 0, R = 0;
      int sizeA = 0, sizeB = 0;
      bool ok = true;
      for (int x = 0; x < g.n; x++) {
        if (x == a || x == b) continue;
        if (g.edge(x, a) && g.edge(x, b)) R |= 1u << x;
        else if (g.edge(x, a)) A |= 1u << x, sizeA++;
        else if (g.edge(x, b)) B |= 1u << x, sizeB++;
        else ok = false;
      }
      if (!ok || sizeA != sizeB || sizeA == 0) continue;
      for (int x = 0; x < g.n; x++) {
        if ((A >> x & 1) && (g.adj[x] & (B | R))) ok = false;
        if ((B >> x & 1) && (g.adj[x] & R)) ok = false;
      }
      if (ok) return true;
    }
  return false;
}

// Checks the proof for the eigenvector x of lam < 1. central[v] says that v has eccentricity <= 2.
bool proofStepsHold(const Graph& g, const vector<bool>& central, double lam, vector<double> x) {
  int n = g.n;
  int up = std::max_element(x.begin(), x.end()) - x.begin();
  int um = std::min_element(x.begin(), x.end()) - x.begin();
  double scale = 2 / (x[up] - x[um]);
  for (double& t : x) t *= scale;
  double beta = x[up], gamma = -x[um], alpha = 1 - lam;
  vector<double> trunc(n), phi(n);
  for (int v = 0; v < n; v++) {
    trunc[v] = std::min(alpha * beta, std::max(-alpha * gamma, x[v]));
    phi[v] = trunc[v] - alpha * (beta - gamma);
  }
  // The extreme vertices are at distance at least three and lie outside C.
  if (central[up] || central[um] || (g.adj[up] & g.adj[um]) || g.edge(up, um)) return false;
  double energy = 0, total = 0, overC = 0;
  int c = 0;
  for (int v = 0; v < n; v++) {
    if (g.edge(v, up) && x[v] < alpha * beta - STEP_TOL) return false;
    if (g.edge(v, um) && x[v] > -alpha * gamma + STEP_TOL) return false;
    if (x[v] * phi[v] > alpha * beta * gamma + STEP_TOL) return false;
    total += lam * x[v] * phi[v];
    if (central[v]) c++, overC += lam * x[v] * phi[v];
    for (int w = 0; w < v; w++)
      if (g.edge(v, w)) energy += (x[v] - x[w]) * (trunc[v] - trunc[w]);
  }
  if (std::fabs(energy - total) > STEP_TOL) return false;
  return energy - overC >= 2 * c * alpha * alpha - 2 * lam * alpha * alpha * beta * gamma - STEP_TOL;
}

int main() {
  long graphs = 0, small = 0, violations = 0, equal = 0, extremal = 0, mismatches = 0, badSteps = 0;
  std::string line;
  while (std::getline(std::cin, line)) {
    Graph g = parseGraph6(line);
    int n = g.n, c = 0;
    graphs++;
    vector<bool> central(n);
    for (int v = 0; v < n; v++) {
      unsigned ball = g.adj[v] | 1u << v;
      for (int w = 0; w < n; w++)
        if (g.edge(v, w)) ball |= g.adj[w];
      central[v] = ball == (1u << n) - 1;
      c += central[v];
    }
    double k = (n - c) / 2.0, s = n - k + 1;
    double bound = (s - std::sqrt(s * s - 4 * (n - 2 * k))) / 2;

    vector<vector<double>> lap(n, vector<double>(n, 0)), vecs;
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++)
        if (g.edge(i, j)) lap[i][i]++, lap[i][j] = -1;
    vector<double> vals;
    eigen(lap, vals, vecs);
    vector<int> order(n);
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](int i, int j) { return vals[i] < vals[j]; });
    double lam = vals[order[1]];

    if (lam < bound - EQ_TOL) violations++, std::cout << "VIOLATION " << line << "\n";
    if (c < n) {
      bool isEqual = std::fabs(lam - bound) < EQ_TOL, isExt = isExtremal(g);
      equal += isEqual;
      extremal += isExt;
      if (isEqual != isExt) mismatches++, std::cout << "MISMATCH " << line << "\n";
    }
    if (lam < 1 - EQ_TOL) {
      small++;
      vector<double> x(n), minus(n);
      for (int v = 0; v < n; v++) x[v] = vecs[v][order[1]], minus[v] = -x[v];
      if (!proofStepsHold(g, central, lam, x) || !proofStepsHold(g, central, lam, minus))
        badSteps++, std::cout << "PROOF STEP " << line << "\n";
    }
  }
  std::printf("graphs %ld, lambda_2<1 %ld, violations %ld, equality %ld, extremal %ld, "
              "mismatches %ld, failed steps %ld\n",
              graphs, small, violations, equal, extremal, mismatches, badSteps);
  return violations || mismatches || badSteps;
}
