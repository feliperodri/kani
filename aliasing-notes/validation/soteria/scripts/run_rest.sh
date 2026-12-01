#!/bin/bash
bash /work/scripts/run_jobs.sh /work/jobs_kani.tsv /work/results/kani_aliasing.csv /work/logs/kani
bash /work/scripts/run_jobs.sh /work/jobs_contracts.tsv /work/results/contracts.csv /work/logs/contracts
